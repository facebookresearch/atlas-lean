/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.ProductMeasure
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Logic.Function.DependsOn
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Independence.InfinitePi

/-!
# Expected state-deviation correlation under an indel process

A binary sequence evolves along an edge by substitutions, deletions and insertions: every present
site flips its state at rate `ν`, is deleted at rate `μ`, and gives birth at rate `λ` to a site of
uniform state immediately to its right. The state deviation of a sequence is its number of zeros
minus half its length. This file builds the process on the fork `r → u → (a, b)`, as a function of
independent uniform draws, and computes the mean of the product of the state deviations at the two
leaves.

## Main definitions

* `IndelNoise` and `noiseLaw`: the uniform draws, one for each branch, site, heap address, event
  step and coordinate, and their product law.
* `truncatedSiteDescs` and `siteDescs`: the descendants of one site, by a recursion over its events
  with bounded fuel, and the eventual value of that recursion.
* `evolveEdge`, `stemSeq`, `leafSeqA`, `leafSeqB`: the sequences of the fork, from an i.i.d. uniform
  root sequence.
* `stemDev`, `leafDevA`, `leafDevB`, `corrStatistic`: the state deviations and their product.

## Main result

* `expected_deviationCorrelation`: the mean and the variance of the number of descendants of one
  site, the decay of the expected state deviation along each edge, the mean of the product at the
  leaves, and its form under a molecular clock, which gives an additive tree metric.

## Implementation notes

The definitions keep the names, the namespace and the docstrings they had as wanted statements.
The docstrings of `ForkBranch` and `IndelNoise` say, without proof, that the layout of the draws
keeps the parts of the process disjoint. The proof below shows it (`readSet`,
`disjoint_readSet_children`, `dependsOn_siteDescs`) and gets independence from
`measurePreserving_splice`: two independent noises spliced along any set of coordinates have the
noise law again.

The proof is derived here. The first event of a site is a race of three exponential clocks, so an
expectation over the process solves a linear differential equation in the time left
(`integral_oneEvent`). Rates may be zero, so the law of competing clocks in
`MathlibExt.Probability.Distributions.CompetingExponentialClocks`, which is for positive rates, is
not used. In the truncated recursion each unresolved site is given its expected final value, which
makes the expectations exact for every fuel (`integral_siteSum`, `integral_siteSum_sq`). The number
of events has a mean square bounded uniformly in the fuel (`integral_eventCount_sq_le`), hence the
recursion is resolved almost surely, and dominated convergence gives the moments of one site
(`siteDescs_moments`). For the fork, distinct sites are independent, and each edge is averaged with
its parental sequence fixed.

The sources are cited in the docstring of `expected_deviationCorrelation`.
-/

@[expose] public section

namespace WantedExt.Biology.IndelStateDeviationCorrelationWanted

open MeasureTheory ProbabilityTheory
open scoped unitInterval

/-- Number of zeros (`false` entries) of a binary root sequence `s` of length `k`. -/
noncomputable def rootZeroCount (k : ℕ) (s : Fin k → Bool) : ℕ :=
  (Finset.univ.filter (fun i => s i = false)).card

/-- State deviation of a binary sequence with length `K` and `Z` zeros:
`Δ = Z - K / 2`. -/
noncomputable def stateDeviation (K Z : ℕ) : ℝ := (Z : ℝ) - (K : ℝ) / 2

/-- State deviation of a binary sequence stored as a list (`false` is state `0`). -/
noncomputable def seqDev : List Bool → ℝ :=
  fun s => stateDeviation s.length (List.count false s)

/-- Alignment-free statistic `D(a,b) = Δ_a Δ_b`: the product of the state
deviations at the leaves `a` and `b`. -/
noncomputable def corrStatistic {Ω : Type*} (Δa Δb : Ω → ℝ) : Ω → ℝ :=
  fun ω => Δa ω * Δb ω

/-- Per-edge state-deviation decay factor `e^{-(2ν+μ)t}` of an edge with
substitution rate `ν`, deletion rate `μ` and length `t`. -/
noncomputable def channelDecay (nu mu t : ℝ) : ℝ := Real.exp (-(2 * nu + mu) * t)

/-- Per-edge expected-length growth factor `e^{-(μ-λ)t}` of an edge with
deletion rate `μ`, insertion rate `λ` and length `t`. -/
noncomputable def lengthGrowth (mu lam t : ℝ) : ℝ := Real.exp (-(mu - lam) * t)

/-- Molecular-clock rate `β = 4ν+μ+λ` for shared substitution rate `ν`,
deletion rate `μ` and insertion rate `λ`. -/
noncomputable def clockRate (nu mu lam : ℝ) : ℝ := 4 * nu + mu + lam

/-- Molecular-clock scale `κ = k e^{-(μ-λ)(t_u+t)}/4` for root length `k`,
shared deletion rate `μ` and insertion rate `λ`, stem length `t_u` and
leaf time `t`. -/
noncomputable def clockScale (k : ℕ) (mu lam tu t : ℝ) : ℝ :=
  (k : ℝ) * Real.exp (-(mu - lam) * (tu + t)) / 4

/-- Noise-slice tags of the fork `r → u → (a, b)`: the root-state slice, the
stem edge, the two leaf edges, and a probe slice for the single-ancestral-site count. The
slices are laid out so that disjoint slices give independent subtrees given the parent
sequence; this is not proved here. -/
inductive ForkBranch
  | root | stem | leafA | leafB | probe

/-- Noise space of the indel fork: one unit-interval draw per
`(branch, site, heap address, event step, coordinate)` tuple. Coordinates `0`,
`1` and `2` drive the substitution, deletion and insertion clocks of one
event; coordinate `3` draws uniform states for insertions and root sites.
Each site uses its own site index. The noise is laid out so that fresh heap addresses
(`2 * addr + 1`, `2 * addr + 2`) and incremented steps keep every event's draws disjoint;
this is not proved here. -/
abbrev IndelNoise := (ForkBranch × ℕ × ℕ × ℕ × Fin 4) → unitInterval

/-- The infinite product of unit-interval volume measures over all noise
coordinates. This is the probability measure supplying independent uniforms
to the indel construction. -/
noncomputable def noiseLaw : Measure IndelNoise :=
  Measure.infinitePi
    (fun _ : ForkBranch × ℕ × ℕ × ℕ × Fin 4 => (volume : Measure unitInterval))

/-- Exponential clock of rate `r` from a uniform draw `u`, with remaining time `t_rem`: for
`r > 0` the clock is `-(log u)/r`, with `log 0` taken as `0` (so `u = 0` gives `0`); for
`r ≤ 0` it is `t_rem + 1`, beyond the remaining time, so the event never fires. -/
noncomputable def expClock (u : unitInterval) (r t_rem : ℝ) : ℝ :=
  if r ≤ 0 then t_rem + 1 else -Real.log (u : ℝ) / r

/-- Fuel-truncated descendants of one site of state `s` on an edge with rates
`(ν, μ, λ)` and remaining time `t_rem`, reading event `(addr, step)` of site
`site` on noise slice `b`. The next event is the minimum of the substitution,
deletion and insertion clocks (ties broken towards substitution, then
deletion): past the horizon the site survives as `[s]`; substitution flips the
state and continues the same lineage; deletion returns `[]`; insertion draws a
child state, `1` exactly when its draw is below `1/2`, and concatenates the parent's and the
child's descendants in order, on fresh heap addresses. Fuel `0` returns the unresolved site `[s]`;
with all rates zero every site survives unchanged. -/
noncomputable def truncatedSiteDescs (u : IndelNoise) (b : ForkBranch) (site : ℕ)
    (nu mu lam t_rem : ℝ) (s : Bool) (addr step : ℕ) : ℕ → List Bool
  | 0 => [s]
  | f + 1 =>
      let cF := expClock (u (b, site, addr, step, 0)) nu t_rem
      let cD := expClock (u (b, site, addr, step, 1)) mu t_rem
      let cB := expClock (u (b, site, addr, step, 2)) lam t_rem
      let dt := min cF (min cD cB)
      if t_rem < dt then [s]
      else if cF ≤ cD ∧ cF ≤ cB then
        truncatedSiteDescs u b site nu mu lam (t_rem - dt) (!s) addr (step + 1) f
      else if cD ≤ cB then []
      else
        let sNew : Bool := decide ((u (b, site, addr, step, 3) : ℝ) < 1 / 2)
        (truncatedSiteDescs u b site nu mu lam (t_rem - dt) s (2 * addr + 1) 0 f) ++
          (truncatedSiteDescs u b site nu mu lam (t_rem - dt) sNew (2 * addr + 2) 0 f)

/-- The eventual stabilized value of `truncatedSiteDescs` as fuel increases,
if it exists; otherwise the unresolved site `[s]`. This specifies the value on
noise without an eventual descendant list. Each present site carries its own clocks, so an
empty parent sequence stays empty. -/
noncomputable def siteDescs (u : IndelNoise) (b : ForkBranch) (site : ℕ)
    (nu mu lam t : ℝ) (s : Bool) (addr step : ℕ) : List Bool := by
  classical
  exact if hs : ∃ g, ∃ f₀ : ℕ, ∀ f ≥ f₀,
      truncatedSiteDescs u b site nu mu lam t s addr step f = g then
    hs.choose else [s]

/-- Root sequence of length `k`: site `i` takes state `1` (`true`) exactly when its draw on
the root noise slice is below `1/2`, so the root is i.i.d. uniform on `{0, 1}` under
`noiseLaw`. -/
noncomputable def rootSeq (k : ℕ) (u : IndelNoise) : Fin k → Bool :=
  fun i => decide ((u (ForkBranch.root, i.val, 0, 0, 3) : ℝ) < 1 / 2)

/-- Length and zero count of the root sequence. -/
noncomputable def rootCounts (k : ℕ) (u : IndelNoise) : ℕ × ℕ :=
  (k, rootZeroCount k (rootSeq k u))

/-- State deviation of the root sequence. -/
noncomputable def rootDev (k : ℕ) (u : IndelNoise) : ℝ :=
  stateDeviation k (rootZeroCount k (rootSeq k u))

/-- Evolution of a parental sequence along one edge with rates `(ν, μ, λ)` and
length `t`: the `j`-th site evolves independently on noise slice `(b, j)` and
the descendant lists are concatenated in order, so insertions land immediately
to their right. The empty sequence stays empty. -/
noncomputable def evolveEdge (u : IndelNoise) (b : ForkBranch) (nu mu lam t : ℝ)
    (parent : List Bool) : List Bool :=
  (List.range parent.length).flatMap fun j =>
    siteDescs u b j nu mu lam t (parent.getD j false) 0 0

/-- Sequence at the fork parent `u`: the root sequence evolved along the stem
edge. -/
noncomputable def stemSeq (k : ℕ) (u : IndelNoise) (nuU muU lamU tu : ℝ) :
    List Bool :=
  evolveEdge u ForkBranch.stem nuU muU lamU tu (List.ofFn (rootSeq k u))

/-- Sequence at leaf `a`: the `u` sequence evolved along the leaf edge. -/
noncomputable def leafSeqA (k : ℕ) (u : IndelNoise)
    (nuU muU lamU tu nuA muA lamA ta : ℝ) : List Bool :=
  evolveEdge u ForkBranch.leafA nuA muA lamA ta (stemSeq k u nuU muU lamU tu)

/-- Sequence at leaf `b`: the `u` sequence evolved along the leaf edge. -/
noncomputable def leafSeqB (k : ℕ) (u : IndelNoise)
    (nuU muU lamU tu nuB muB lamB tb : ℝ) : List Bool :=
  evolveEdge u ForkBranch.leafB nuB muB lamB tb (stemSeq k u nuU muU lamU tu)

/-- Length and zero count of the sequence at the fork parent `u`. -/
noncomputable def stemCounts (k : ℕ) (nuU muU lamU tu : ℝ) (u : IndelNoise) :
    ℕ × ℕ :=
  let s := stemSeq k u nuU muU lamU tu
  (s.length, List.count false s)

/-- State deviation of the sequence at the fork parent `u`. -/
noncomputable def stemDev (k : ℕ) (nuU muU lamU tu : ℝ) (u : IndelNoise) : ℝ :=
  seqDev (stemSeq k u nuU muU lamU tu)

/-- State deviation of the sequence at leaf `a`. -/
noncomputable def leafDevA (k : ℕ) (nuU muU lamU tu nuA muA lamA ta : ℝ)
    (u : IndelNoise) : ℝ :=
  seqDev (leafSeqA k u nuU muU lamU tu nuA muA lamA ta)

/-- State deviation of the sequence at leaf `b`. -/
noncomputable def leafDevB (k : ℕ) (nuU muU lamU tu nuB muB lamB tb : ℝ)
    (u : IndelNoise) : ℝ :=
  seqDev (leafSeqB k u nuU muU lamU tu nuB muB lamB tb)

/-- Descendant count of one ancestral site of state `s` on an edge with rates
`(ν, μ, λ)` and length `t`, on noise slice `b`: the length of `siteDescs` started from that
one site. -/
noncomputable def singleSiteCount (b : ForkBranch) (nu mu lam t : ℝ) (s : Bool)
    (u : IndelNoise) : ℕ :=
  (siteDescs u b 0 nu mu lam t s 0 0).length

section Proof

open Set Filter
open scoped Topology ENNReal

/-! ### Splicing two independent noises -/

/-- Coordinates of the noise. -/
private abbrev Coord := ForkBranch × ℕ × ℕ × ℕ × Fin 4

private instance instIsProbabilityMeasureNoiseLaw : IsProbabilityMeasure noiseLaw := by
  unfold noiseLaw; infer_instance

open Classical in
/-- The noise that agrees with `u` on the coordinates in `S` and with `v` elsewhere. -/
private noncomputable def splice (S : Set Coord) (u v : IndelNoise) : IndelNoise :=
  fun i => if i ∈ S then u i else v i

private lemma splice_of_mem {S : Set Coord} (u v : IndelNoise) {i : Coord} (hi : i ∈ S) :
    splice S u v i = u i := by simp [splice, hi]

private lemma splice_of_notMem {S : Set Coord} (u v : IndelNoise) {i : Coord} (hi : i ∉ S) :
    splice S u v i = v i := by simp [splice, hi]

/-- Splicing two independent noises along any set of coordinates gives the noise law again. All
the independence in the proof comes from this. -/
private lemma measurePreserving_splice (S : Set Coord) :
    MeasurePreserving (fun p : IndelNoise × IndelNoise => splice S p.1 p.2)
      (noiseLaw.prod noiseLaw) noiseLaw := by
  classical
  have hm : Measurable fun p : IndelNoise × IndelNoise => splice S p.1 p.2 := by
    refine measurable_pi_iff.mpr fun i => ?_
    by_cases hi : i ∈ S
    · simpa only [splice_of_mem _ _ hi] using measurable_fst.eval
    · simpa only [splice_of_notMem _ _ hi] using measurable_snd.eval
  refine ⟨hm, Measure.eq_infinitePi _ fun s t ht => ?_⟩
  rw [Measure.map_apply hm (MeasurableSet.pi s.countable_toSet fun i _ => ht i)]
  have hpre : (fun p : IndelNoise × IndelNoise => splice S p.1 p.2) ⁻¹' Set.pi (s : Set Coord) t =
      Set.pi (s.filter (· ∈ S) : Set Coord) t ×ˢ Set.pi (s.filter (· ∉ S) : Set Coord) t := by
    ext p
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_prod, Finset.mem_coe, Finset.mem_filter,
      and_imp]
    constructor
    · intro h
      exact ⟨fun i hi hS => by simpa [splice_of_mem _ _ hS] using h i hi,
        fun i hi hS => by simpa [splice_of_notMem _ _ hS] using h i hi⟩
    · rintro ⟨h₁, h₂⟩ i hi
      by_cases hS : i ∈ S
      · rw [splice_of_mem _ _ hS]; exact h₁ i hi hS
      · rw [splice_of_notMem _ _ hS]; exact h₂ i hi hS
  rw [hpre, Measure.prod_prod, noiseLaw, Measure.infinitePi_pi _ fun i _ => ht i,
    Measure.infinitePi_pi _ fun i _ => ht i, Finset.prod_filter_mul_prod_filter_not]

private lemma integral_prod_splice (S : Set Coord) {X : IndelNoise → ℝ}
    (hX : AEStronglyMeasurable X noiseLaw) :
    ∫ p, X (splice S p.1 p.2) ∂(noiseLaw.prod noiseLaw) = ∫ u, X u ∂noiseLaw := by
  have h := measurePreserving_splice S
  rw [← integral_map h.measurable.aemeasurable (by rwa [h.map_eq]), h.map_eq]

/-- Integrate over the coordinates outside `S` first, then over those in `S`. -/
private lemma integral_splice (S : Set Coord) {X : IndelNoise → ℝ} (hX : Integrable X noiseLaw) :
    ∫ u, X u ∂noiseLaw = ∫ u, ∫ v, X (splice S u v) ∂noiseLaw ∂noiseLaw := by
  rw [← integral_prod_splice S hX.aestronglyMeasurable]
  exact integral_prod _ ((measurePreserving_splice S).integrable_comp_of_integrable hX)

/-- Integrate over the coordinates in `S` first, then over the others. -/
private lemma integral_splice_symm (S : Set Coord) {X : IndelNoise → ℝ}
    (hX : Integrable X noiseLaw) :
    ∫ u, X u ∂noiseLaw = ∫ v, ∫ u, X (splice S u v) ∂noiseLaw ∂noiseLaw := by
  rw [← integral_prod_splice S hX.aestronglyMeasurable]
  exact integral_prod_symm _ ((measurePreserving_splice S).integrable_comp_of_integrable hX)

/-- Functions of disjoint sets of coordinates are uncorrelated. -/
private lemma integral_mul_of_dependsOn {S T : Set Coord} (hST : Disjoint S T)
    {X Y : IndelNoise → ℝ} (hX : DependsOn X S) (hY : DependsOn Y T)
    (hXm : AEStronglyMeasurable X noiseLaw) (hYm : AEStronglyMeasurable Y noiseLaw) :
    ∫ u, X u * Y u ∂noiseLaw = (∫ u, X u ∂noiseLaw) * ∫ u, Y u ∂noiseLaw := by
  have hXs : ∀ u v, X (splice S u v) = X u := fun u v => hX fun i hi => splice_of_mem u v hi
  have hYs : ∀ u v, Y (splice S u v) = Y v := fun u v =>
    hY fun i hi => splice_of_notMem u v (Set.disjoint_right.mp hST hi)
  change ∫ u, (X * Y) u ∂noiseLaw = _
  rw [← integral_prod_splice S (hXm.mul hYm)]
  simp only [Pi.mul_apply, hXs, hYs]
  exact integral_prod_mul X Y

/-! ### One exponential clock -/

private lemma expClock_nonneg (z : I) (r : ℝ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ expClock z r t := by
  unfold expClock
  split_ifs with h
  · linarith
  · exact div_nonneg (neg_nonneg.mpr (Real.log_nonpos z.2.1 z.2.2)) (not_le.mp h).le

private lemma measurable_expClock (r : ℝ) : Measurable fun p : I × ℝ => expClock p.1 r p.2 := by
  unfold expClock
  split_ifs
  · fun_prop
  · exact ((Real.measurable_log.comp measurable_fst.subtype_coe).neg).div_const r

/-- Up to the horizon, a clock of rate `r` rings after `y` with probability `exp (-(r y))`,
whether or not ringing at `y` counts. -/
private lemma integral_expClock_tail {r t y : ℝ} (hr : 0 ≤ r) (hy : 0 ≤ y) (hyt : y ≤ t) :
    ∫ z : I, (if y ≤ expClock z r t then (1 : ℝ) else 0) = Real.exp (-r * y) ∧
    ∫ z : I, (if y < expClock z r t then (1 : ℝ) else 0) = Real.exp (-r * y) := by
  rcases hr.eq_or_lt with rfl | hr
  · simp [expClock, show y ≤ t + 1 by linarith, show y < t + 1 by linarith]
  have he : Real.exp (-r * y) ∈ I := ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by nlinarith)⟩
  have key : ∀ (p : I → Prop) [DecidablePred p] (s : Set I), MeasurableSet s →
      volume s = ENNReal.ofReal (Real.exp (-r * y)) → (∀ z : I, 0 < (z : ℝ) → (p z ↔ z ∈ s)) →
      ∫ z : I, (if p z then (1 : ℝ) else 0) = Real.exp (-r * y) := by
    intro p _ s hs hvol hps
    have h : ∀ᵐ z : I, (if p z then (1 : ℝ) else 0) = s.indicator 1 z := by
      filter_upwards [Measure.ae_ne volume (0 : I)] with z hz
      have hz' := hps z (unitInterval.pos_iff_ne_zero.mpr hz)
      by_cases hzs : z ∈ s
      · rw [ite_eq_left (hz'.mpr hzs), indicator_of_mem hzs, Pi.one_apply]
      · rw [ite_eq_right (mt hz'.mp hzs), indicator_of_notMem hzs]
    rw [integral_congr_ae h, integral_indicator_one hs, measureReal_def, hvol,
      ENNReal.toReal_ofReal he.1]
  constructor
  · refine key _ (Iic ⟨_, he⟩) measurableSet_Iic (unitInterval.volume_Iic _) fun z hz => ?_
    rw [expClock, ite_eq_right (not_le.mpr hr), le_div_iff₀ hr, mem_Iic, ← Subtype.coe_le_coe,
      ← Real.log_le_iff_le_exp hz]
    constructor <;> intro h <;> linarith
  · refine key _ (Iio ⟨_, he⟩) measurableSet_Iio (unitInterval.volume_Iio _) fun z hz => ?_
    rw [expClock, ite_eq_right (not_le.mpr hr), lt_div_iff₀ hr, mem_Iio, ← Subtype.coe_lt_coe,
      ← Real.log_lt_iff_lt_exp hz]
    constructor <;> intro h <;> linarith

/-- Up to the horizon, a clock of rate `r` has density `r exp (-(r y))`. -/
private lemma integral_expClock {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) (g : ℝ → ℝ) :
    ∫ z : I, (if expClock z r t ≤ t then g (expClock z r t) else 0) =
      ∫ y in (0 : ℝ)..t, r * Real.exp (-r * y) * g y := by
  rcases hr.eq_or_lt with rfl | hr
  · simp [expClock]
  set φ : ℝ → ℝ := fun z => if -Real.log z / r ≤ t then g (-Real.log z / r) else 0 with hφ
  have h₁ : ∫ z : I, (if expClock z r t ≤ t then g (expClock z r t) else 0) =
      ∫ z in Icc (0 : ℝ) 1, φ z := by
    refine Eq.trans ?_ (unitInterval.measurePreserving_coe.integral_comp
      unitInterval.measurableEmbedding_coe φ)
    simp only [hφ, expClock, not_le.mpr hr, ↓reduceIte]
  have himg : (fun y => Real.exp (-r * y)) '' Icc 0 t = Icc (Real.exp (-r * t)) 1 := by
    ext z
    constructor
    · rintro ⟨y, ⟨hy0, hyt⟩, rfl⟩
      exact ⟨Real.exp_le_exp.mpr (by nlinarith), Real.exp_le_one_iff.mpr (by nlinarith)⟩
    · rintro ⟨hz0, hz1⟩
      have hz : 0 < z := (Real.exp_pos _).trans_le hz0
      refine ⟨-Real.log z / r,
        ⟨div_nonneg (neg_nonneg.mpr (Real.log_nonpos hz.le hz1)) hr.le, ?_⟩, ?_⟩
      · rw [div_le_iff₀ hr]
        linarith [(Real.le_log_iff_exp_le hz).mpr hz0]
      · change Real.exp (-r * (-Real.log z / r)) = z
        rw [show -r * (-Real.log z / r) = Real.log z by field_simp, Real.exp_log hz]
  -- on `(0, exp (-(r t)))` the clock rings after the horizon
  have h₂ : ∫ z in Icc (0 : ℝ) 1, φ z = ∫ z in Icc (Real.exp (-r * t)) 1, φ z := by
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Icc.nullMeasurableSet
      (Icc_subset_Icc_left (Real.exp_pos _).le) ?_
    filter_upwards [Measure.ae_ne volume (0 : ℝ)] with z hz0 hz
    have hzpos : 0 < z := lt_of_le_of_ne hz.1.1 (Ne.symm hz0)
    have hzlt : z < Real.exp (-r * t) := not_le.mp fun h => hz.2 ⟨h, hz.1.2⟩
    simp only [hφ]
    rw [ite_eq_right]
    rw [not_le, lt_div_iff₀ hr]
    linarith [(Real.log_lt_iff_lt_exp hzpos).mpr hzlt]
  have hd : ∀ y ∈ Icc 0 t, HasDerivWithinAt (fun y => Real.exp (-r * y))
      (Real.exp (-r * y) * (-r * 1)) (Icc 0 t) y :=
    fun y _ => ((hasDerivAt_id y).const_mul (-r)).exp.hasDerivWithinAt
  have hinj : InjOn (fun y => Real.exp (-r * y)) (Icc 0 t) := fun y _ y' _ h =>
    mul_left_cancel₀ (neg_ne_zero.mpr hr.ne') (Real.exp_injective h)
  rw [h₁, h₂, ← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Icc hd hinj,
    intervalIntegral.integral_of_le ht, ← integral_Icc_eq_integral_Ioc]
  refine setIntegral_congr_fun measurableSet_Icc fun y hy => ?_
  have h : -Real.log (Real.exp (-r * y)) / r = y := by rw [Real.log_exp]; field_simp
  simp only [hφ, h, hy.2, ↓reduceIte, smul_eq_mul]
  rw [show Real.exp (-r * y) * (-r * 1) = -(r * Real.exp (-r * y)) by ring, abs_neg,
    abs_of_nonneg (by positivity)]

/-- A uniform draw below `1/2` is a fair coin. -/
private lemma integral_coin (g : Bool → ℝ) :
    ∫ z : I, g (decide ((z : ℝ) < 1 / 2)) = (g false + g true) / 2 := by
  have hhalf : ((1 : ℝ) / 2) ∈ I := ⟨by norm_num, by norm_num⟩
  have h : ∀ z : I, g (decide ((z : ℝ) < 1 / 2)) =
      g false + (Iio (⟨_, hhalf⟩ : I)).indicator (fun _ => g true - g false) z := by
    intro z
    have hz' : z ∈ Iio (⟨_, hhalf⟩ : I) ↔ (z : ℝ) < 1 / 2 := by
      rw [mem_Iio, ← Subtype.coe_lt_coe]
    by_cases hz : (z : ℝ) < 1 / 2
    · rw [indicator_of_mem (hz'.mpr hz), decide_eq_true hz]; ring
    · rw [indicator_of_notMem (mt hz'.mp hz), decide_eq_false hz, add_zero]
  simp only [h]
  rw [integral_add (integrable_const _) ((integrable_const _).indicator measurableSet_Iio),
    integral_indicator_const _ measurableSet_Iio, integral_const, measureReal_def,
    measureReal_def, unitInterval.volume_Iio, ENNReal.toReal_ofReal hhalf.1]
  simp only [measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
  ring

private lemma measurable_coin {Ω : Type*} [MeasurableSpace Ω] (g : Bool → Ω → ℝ)
    (hg : ∀ s, Measurable (g s)) {x : Ω → I} (hx : Measurable x) :
    Measurable fun ω => g (decide ((x ω : ℝ) < 1 / 2)) ω := by
  have h : (fun ω => g (decide ((x ω : ℝ) < 1 / 2)) ω) =
      fun ω => if (x ω : ℝ) < 1 / 2 then g true ω else g false ω := by
    funext ω
    split_ifs with hω <;> simp only [hω, decide_true, decide_false]
  rw [h]
  exact Measurable.ite (measurableSet_lt hx.subtype_coe measurable_const) (hg true) (hg false)

/-! ### The race of the three clocks -/

/-- One event of the recursion with draws `x` and remaining time `t`: `a` if no clock rings, and
otherwise a function of the time left: `F` after a substitution, `D` after a deletion and `G s'`
after the insertion of a site of state `s'`. -/
private noncomputable def oneEvent {α : Type*} (x : Fin 4 → I) (nu mu lam t : ℝ) (a : α)
    (D F : ℝ → α) (G : Bool → ℝ → α) : α :=
  let cF := expClock (x 0) nu t
  let cD := expClock (x 1) mu t
  let cB := expClock (x 2) lam t
  let dt := min cF (min cD cB)
  if t < dt then a
  else if cF ≤ cD ∧ cF ≤ cB then F (t - dt)
  else if cD ≤ cB then D (t - dt)
  else G (decide ((x 3 : ℝ) < 1 / 2)) (t - dt)

/-- The part of one event in which clock `i`, of rate `r`, rings before the horizon `t`, say at
time `y`: `A y` and `B y` compare the two other clocks with `y`, and `H y` is the outcome. -/
private noncomputable def firstClock (i : Fin 4) (r t : ℝ) (A B H : ℝ → I → ℝ) (x : Fin 4 → I) :
    ℝ :=
  let y := expClock (x i) r t
  if y ≤ t then A y (x (i.succAbove 0)) * B y (x (i.succAbove 1)) * H y (x (i.succAbove 2)) else 0

/-- Integrate the other draws at the ringing time of clock `i`, then that time. -/
private lemma integral_firstClock (i : Fin 4) {r r₁ r₂ q t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t)
    (hq : r + r₁ + r₂ = q) {A B H : ℝ → I → ℝ} {h : ℝ → ℝ}
    (hA : Measurable fun p : ℝ × I => A p.1 p.2) (hB : Measurable fun p : ℝ × I => B p.1 p.2)
    (hH : Measurable fun p : ℝ × I => H p.1 p.2) (hA₁ : ∀ y z, |A y z| ≤ 1)
    (hB₁ : ∀ y z, |B y z| ≤ 1) {C : ℝ} (hHC : ∀ y ∈ Icc 0 t, ∀ z, |H y z| ≤ C)
    (hAi : ∀ y ∈ Icc 0 t, ∫ z, A y z = Real.exp (-r₁ * y))
    (hBi : ∀ y ∈ Icc 0 t, ∫ z, B y z = Real.exp (-r₂ * y))
    (hHi : ∀ y ∈ Icc 0 t, ∫ z, H y z = h y) :
    Integrable (firstClock i r t A B H) ∧
    ∫ x, firstClock i r t A B H x = ∫ y in (0 : ℝ)..t, r * Real.exp (-q * y) * h y := by
  have hc : Measurable fun z : I => expClock z r t :=
    (measurable_expClock r).comp (measurable_id.prodMk measurable_const)
  let g : I × (Fin 3 → I) → ℝ := fun p => if expClock p.1 r t ≤ t then
    A (expClock p.1 r t) (p.2 0) * B (expClock p.1 r t) (p.2 1) * H (expClock p.1 r t) (p.2 2)
    else 0
  have hm : ∀ j : Fin 3, Measurable fun p : I × (Fin 3 → I) => (expClock p.1 r t, p.2 j) :=
    fun j => (hc.comp measurable_fst).prodMk measurable_snd.eval
  have hgm : Measurable g :=
    Measurable.ite (measurableSet_le (hc.comp measurable_fst) measurable_const)
      (((hA.comp (hm 0)).mul (hB.comp (hm 1))).mul (hH.comp (hm 2))) measurable_const
  have hgi : Integrable g (volume.prod volume) := by
    refine Integrable.of_bound hgm.aestronglyMeasurable |C| (ae_of_all _ fun p => ?_)
    simp only [g]
    split_ifs with hp
    · rw [Real.norm_eq_abs, abs_mul, abs_mul]
      calc
        _ ≤ 1 * 1 * |C| := mul_le_mul (mul_le_mul (hA₁ _ _) (hB₁ _ _) (abs_nonneg _) zero_le_one)
          ((hHC _ ⟨expClock_nonneg _ _ ht, hp⟩ _).trans (le_abs_self C)) (abs_nonneg _)
          (by norm_num)
        _ = |C| := by ring
    · simp
  have he : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => I) i) volume
      (volume.prod volume) := volume_preserving_piFinSuccAbove _ i
  have hfg : firstClock i r t A B H =
      fun x => g (MeasurableEquiv.piFinSuccAbove (fun _ => I) i x) := rfl
  have hinner : ∀ z : I, ∫ w : Fin 3 → I, g (z, w) = if expClock z r t ≤ t then
      (fun y => Real.exp (-r₁ * y) * Real.exp (-r₂ * y) * h y) (expClock z r t) else 0 := by
    intro z
    simp only [g]
    split_ifs with hz
    · have hy : expClock z r t ∈ Icc 0 t := ⟨expClock_nonneg _ _ ht, hz⟩
      have hp := integral_fintype_prod_volume_eq_prod
        (![A (expClock z r t), B (expClock z r t), H (expClock z r t)] : Fin 3 → I → ℝ)
      simp only [Fin.prod_univ_three] at hp
      rw [← hAi _ hy, ← hBi _ hy, ← hHi _ hy]
      exact hp
    · simp
  have hi := he.integrable_comp_of_integrable hgi
  rw [hfg]
  refine ⟨hi, ?_⟩
  rw [he.integral_comp' g, integral_prod _ hgi]
  simp only [hinner]
  refine (integral_expClock hr ht
    fun y => Real.exp (-r₁ * y) * Real.exp (-r₂ * y) * h y).trans ?_
  refine intervalIntegral.integral_congr fun y _ => ?_
  rw [← hq, show -(r + r₁ + r₂) * y = -r * y + -r₁ * y + -r₂ * y by ring, Real.exp_add,
    Real.exp_add]
  ring

/-- The outcomes of the race, sorted by the clock that rings first. -/
private lemma race_eq_add (c₀ c₁ c₂ t a : ℝ) (D F G : ℝ → ℝ) :
    (if t < min c₀ (min c₁ c₂) then a
      else if c₀ ≤ c₁ ∧ c₀ ≤ c₂ then F (t - min c₀ (min c₁ c₂))
      else if c₁ ≤ c₂ then D (t - min c₀ (min c₁ c₂))
      else G (t - min c₀ (min c₁ c₂))) =
    ((if t < c₀ then 1 else 0) * (if t < c₁ then 1 else 0) * (if t < c₂ then 1 else 0) * 1) * a +
    (if c₀ ≤ t then (if c₀ ≤ c₁ then 1 else 0) * (if c₀ ≤ c₂ then 1 else 0) * F (t - c₀) else 0) +
    (if c₁ ≤ t then (if c₁ < c₀ then 1 else 0) * (if c₁ ≤ c₂ then 1 else 0) * D (t - c₁) else 0) +
    (if c₂ ≤ t then (if c₂ < c₀ then 1 else 0) * (if c₂ < c₁ then 1 else 0) * G (t - c₂)
      else 0) := by
  by_cases h : t < min c₀ (min c₁ c₂)
  · obtain ⟨h₀, h₁, h₂⟩ : t < c₀ ∧ t < c₁ ∧ t < c₂ := by simpa [lt_min_iff] using h
    simp [h₀, h₁, h₂, not_le.mpr h₀, not_le.mpr h₁, not_le.mpr h₂]
  by_cases hF : c₀ ≤ c₁ ∧ c₀ ≤ c₂
  · have hm : min c₀ (min c₁ c₂) = c₀ := min_eq_left (le_min hF.1 hF.2)
    rw [hm, not_lt] at h
    simp [h, hF.1, hF.2, not_lt.mpr h, not_lt.mpr hF.1, not_lt.mpr hF.2]
  by_cases hD : c₁ ≤ c₂
  · have h₁₀ : c₁ < c₀ := not_le.mp fun h' => hF ⟨h', h'.trans hD⟩
    have hm : min c₀ (min c₁ c₂) = c₁ := by rw [min_eq_left hD, min_eq_right h₁₀.le]
    rw [hm, not_lt] at h
    rw [hm]
    simp [h, hD, h₁₀, not_lt.mpr h, not_lt.mpr hD, not_le.mpr h₁₀]
  · have h₂₁ : c₂ < c₁ := not_le.mp hD
    have h₂₀ : c₂ < c₀ := not_le.mp fun h' => hF ⟨h'.trans h₂₁.le, h'⟩
    have hm : min c₀ (min c₁ c₂) = c₂ := by rw [min_eq_right h₂₁.le, min_eq_right h₂₀.le]
    rw [hm, not_lt] at h
    simp [hm, h, h₂₁, h₂₀, not_lt.mpr h, not_le.mpr h₂₀, not_le.mpr h₂₁]

/-- **First-event decomposition.** The expected outcome of one event is `Y t` for the solution `Y`
of the linear equation whose source terms are the outcomes `F`, `D` and `G` weighted by the rates
of their events, started from the outcome `Y 0` without event. -/
private lemma integral_oneEvent {nu mu lam t : ℝ} (hnu : 0 ≤ nu) (hmu : 0 ≤ mu) (hlam : 0 ≤ lam)
    (ht : 0 ≤ t) {D F : ℝ → ℝ} {G : Bool → ℝ → ℝ} (hD : Continuous D) (hF : Continuous F)
    (hG : ∀ s, Continuous (G s)) {Y : ℝ → ℝ}
    (hY : ∀ τ, HasDerivAt Y (-(nu + mu + lam) * Y τ + nu * F τ + mu * D τ +
      lam * ((G false τ + G true τ) / 2)) τ) :
    Integrable (fun x : Fin 4 → I => oneEvent x nu mu lam t (Y 0) D F G) ∧
    ∫ x : Fin 4 → I, oneEvent x nu mu lam t (Y 0) D F G = Y t := by
  -- the comparisons of a time with a clock of rate `r`
  let le : ℝ → ℝ → I → ℝ := fun r y z => if y ≤ expClock z r t then 1 else 0
  let lt : ℝ → ℝ → I → ℝ := fun r y z => if y < expClock z r t then 1 else 0
  have hcm : ∀ r, Measurable fun p : ℝ × I => expClock p.2 r t := fun r =>
    (measurable_expClock r).comp (measurable_snd.prodMk measurable_const)
  have hle : ∀ r, Measurable fun p : ℝ × I => le r p.1 p.2 := fun r =>
    Measurable.ite (measurableSet_le measurable_fst (hcm r)) measurable_const measurable_const
  have hlt : ∀ r, Measurable fun p : ℝ × I => lt r p.1 p.2 := fun r =>
    Measurable.ite (measurableSet_lt measurable_fst (hcm r)) measurable_const measurable_const
  have hle₁ : ∀ r y z, |le r y z| ≤ 1 := fun r y z => by simp only [le]; split_ifs <;> simp
  have hlt₁ : ∀ r y z, |lt r y z| ≤ 1 := fun r y z => by simp only [lt]; split_ifs <;> simp
  have hlei : ∀ {r}, 0 ≤ r → ∀ y ∈ Icc 0 t, ∫ z, le r y z = Real.exp (-r * y) :=
    fun hr y hy => (integral_expClock_tail hr hy.1 hy.2).1
  have hlti : ∀ {r}, 0 ≤ r → ∀ y ∈ Icc 0 t, ∫ z, lt r y z = Real.exp (-r * y) :=
    fun hr y hy => (integral_expClock_tail hr hy.1 hy.2).2
  have hsub : ∀ y ∈ Icc 0 t, t - y ∈ Icc 0 t := fun y hy => ⟨by linarith [hy.2], by linarith [hy.1]⟩
  -- no clock rings
  let q₀ : Fin 4 → I → ℝ := ![lt nu t, lt mu t, lt lam t, fun _ => 1]
  have hi₀ : Integrable fun x : Fin 4 → I => (∏ j, q₀ j (x j)) * Y 0 := by
    have h : ∀ r, Integrable (lt r t) := fun r => .of_bound
      ((hlt r).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable 1
      (ae_of_all _ (hlt₁ r t))
    refine Integrable.mul_const (Integrable.fintype_prod fun j => ?_) _
    fin_cases j
    exacts [h nu, h mu, h lam, integrable_const _]
  have hv₀ : ∫ x : Fin 4 → I, (∏ j, q₀ j (x j)) * Y 0 =
      Real.exp (-(nu + mu + lam) * t) * Y 0 := by
    have htt : t ∈ Icc 0 t := ⟨ht, le_rfl⟩
    rw [integral_mul_const, integral_fintype_prod_volume_eq_prod, Fin.prod_univ_four]
    change (∫ z, lt nu t z) * (∫ z, lt mu t z) * (∫ z, lt lam t z) * (∫ _ : I, (1 : ℝ)) * Y 0 = _
    rw [hlti hnu t htt, hlti hmu t htt, hlti hlam t htt, ← Real.exp_add, ← Real.exp_add]
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one]
    ring_nf
  -- one of the three clocks rings first
  obtain ⟨CF, hCF⟩ := isCompact_Icc.exists_bound_of_continuousOn (hF.continuousOn (s := Icc 0 t))
  obtain ⟨CD, hCD⟩ := isCompact_Icc.exists_bound_of_continuousOn (hD.continuousOn (s := Icc 0 t))
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hG false).continuousOn (s := Icc 0 t))
  obtain ⟨C₁, hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hG true).continuousOn (s := Icc 0 t))
  obtain ⟨hiF, hvF⟩ := integral_firstClock 0 hnu ht (q := nu + mu + lam) rfl (hle mu) (hle lam)
    (H := fun y _ => F (t - y)) (h := fun y => F (t - y))
    (hF.measurable.comp (measurable_const.sub measurable_fst)) (hle₁ mu) (hle₁ lam)
    (fun y hy _ => hCF _ (hsub y hy)) (hlei hmu) (hlei hlam) (fun y _ => by simp)
  obtain ⟨hiD, hvD⟩ := integral_firstClock 1 hmu ht (q := nu + mu + lam) (by ring) (hlt nu)
    (hle lam) (H := fun y _ => D (t - y)) (h := fun y => D (t - y))
    (hD.measurable.comp (measurable_const.sub measurable_fst)) (hlt₁ nu) (hle₁ lam)
    (fun y hy _ => hCD _ (hsub y hy)) (hlti hnu) (hlei hlam) (fun y _ => by simp)
  obtain ⟨hiB, hvB⟩ := integral_firstClock 2 hlam ht (q := nu + mu + lam) (by ring) (hlt nu)
    (hlt mu) (H := fun y z => G (decide ((z : ℝ) < 1 / 2)) (t - y))
    (h := fun y => (G false (t - y) + G true (t - y)) / 2)
    (measurable_coin (fun s (p : ℝ × I) => G s (t - p.1))
      (fun s => (hG s).measurable.comp (measurable_const.sub measurable_fst)) measurable_snd)
    (hlt₁ nu) (hlt₁ mu) (C := max C₀ C₁) (fun y hy z => by
      rcases decide ((z : ℝ) < 1 / 2) with _ | _
      · exact (hC₀ _ (hsub y hy)).trans (le_max_left _ _)
      · exact (hC₁ _ (hsub y hy)).trans (le_max_right _ _))
    (hlti hnu) (hlti hmu) (fun y _ => integral_coin fun s => G s (t - y))
  -- `-exp (-(ν + μ + λ) y) Y (t - y)` is a primitive of the sum of the three integrands
  have hYc : Continuous Y := continuous_iff_continuousAt.mpr fun τ => (hY τ).continuousAt
  have hG₀ := hG false
  have hG₁ := hG true
  have hderiv : ∀ y ∈ uIcc 0 t, HasDerivAt
      (fun y => -(Real.exp (-(nu + mu + lam) * y) * Y (t - y)))
      (nu * Real.exp (-(nu + mu + lam) * y) * F (t - y) +
        mu * Real.exp (-(nu + mu + lam) * y) * D (t - y) +
        lam * Real.exp (-(nu + mu + lam) * y) * ((G false (t - y) + G true (t - y)) / 2)) y := by
    intro y _
    refine ((((hasDerivAt_id y).const_mul (-(nu + mu + lam))).exp.mul
      ((hY (t - y)).comp_const_sub t y)).neg).congr_deriv ?_
    simp only [id]
    ring
  have hsum := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)] at hsum
  have hsplit : (fun x : Fin 4 → I => oneEvent x nu mu lam t (Y 0) D F G) =
      (fun x : Fin 4 → I => (∏ j, q₀ j (x j)) * Y 0) +
        firstClock 0 nu t (le mu) (le lam) (fun y _ => F (t - y)) +
        firstClock 1 mu t (lt nu) (le lam) (fun y _ => D (t - y)) +
        firstClock 2 lam t (lt nu) (lt mu) fun y z => G (decide ((z : ℝ) < 1 / 2)) (t - y) := by
    funext x
    simp only [Pi.add_apply, Fin.prod_univ_four]
    exact race_eq_add _ _ _ _ _ _ _ _
  rw [hsplit]
  refine ⟨((hi₀.add hiF).add hiD).add hiB, ?_⟩
  rw [integral_add' ((hi₀.add hiF).add hiD) hiB, integral_add' (hi₀.add hiF) hiD,
    integral_add' hi₀ hiF, hv₀, hvF, hvD, hvB, add_assoc, add_assoc, ← add_assoc (∫ y in _.._, _),
    hsum]
  simp only [sub_self, sub_zero, mul_zero, Real.exp_zero, one_mul]
  ring

/-- The draws and the horizon select one of the four outcomes, at a time left in `[0, t]`,
whatever the values of the outcomes are. -/
private lemma oneEvent_cases (x : Fin 4 → I) (nu mu lam : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (∀ {α : Type} (a : α) (D F : ℝ → α) (G : Bool → ℝ → α),
      oneEvent x nu mu lam t a D F G = a) ∨
    (∃ τ ∈ Icc 0 t, ∀ {α : Type} (a : α) (D F : ℝ → α) (G : Bool → ℝ → α),
      oneEvent x nu mu lam t a D F G = F τ) ∨
    (∃ τ ∈ Icc 0 t, ∀ {α : Type} (a : α) (D F : ℝ → α) (G : Bool → ℝ → α),
      oneEvent x nu mu lam t a D F G = D τ) ∨
    (∃ s, ∃ τ ∈ Icc 0 t, ∀ {α : Type} (a : α) (D F : ℝ → α) (G : Bool → ℝ → α),
      oneEvent x nu mu lam t a D F G = G s τ) := by
  unfold oneEvent
  dsimp only
  have h0 : 0 ≤ min (expClock (x 0) nu t) (min (expClock (x 1) mu t) (expClock (x 2) lam t)) :=
    le_min (expClock_nonneg _ _ ht) (le_min (expClock_nonneg _ _ ht) (expClock_nonneg _ _ ht))
  split_ifs with h₁ h₂ h₃
  · exact Or.inl fun _ _ _ _ => rfl
  · exact Or.inr (Or.inl ⟨_, ⟨by linarith, by linarith⟩, fun _ _ _ _ => rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨_, ⟨by linarith, by linarith⟩, fun _ _ _ _ => rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨_, _, ⟨by linarith, by linarith⟩, fun _ _ _ _ => rfl⟩))

/-! ### The coordinates that the recursion reads -/

/-- The four coordinates of event `(addr, step)` of a site. -/
private def eventSet (b : ForkBranch) (site addr step : ℕ) : Set Coord :=
  range fun c : Fin 4 => (b, site, addr, step, c)

/-- The coordinates of a site from event `(addr, step)` on: the later steps at `addr`, and all the
steps at the proper descendants of `addr` in the binary heap. The descendants of `addr` at depth
`k` are the addresses `a` with `(a + 1) / 2 ^ k = addr + 1`. -/
private def readSet (b : ForkBranch) (site addr step : ℕ) : Set Coord :=
  {i | i.1 = b ∧ i.2.1 = site ∧
    ∃ k, (i.2.2.1 + 1) / 2 ^ k = addr + 1 ∧ (k = 0 → step ≤ i.2.2.2.1)}

private lemma eventSet_subset_readSet (b : ForkBranch) (site addr step : ℕ) :
    eventSet b site addr step ⊆ readSet b site addr step := by
  rintro _ ⟨c, rfl⟩
  exact ⟨rfl, rfl, 0, by simp, fun _ => le_rfl⟩

private lemma readSet_succ_subset (b : ForkBranch) (site addr step : ℕ) :
    readSet b site addr (step + 1) ⊆ readSet b site addr step := by
  rintro i ⟨h₁, h₂, k, hk, hs⟩
  exact ⟨h₁, h₂, k, hk, fun h => (Nat.le_succ _).trans (hs h)⟩

private lemma readSet_child_subset (b : ForkBranch) (site addr step : ℕ) {addr' : ℕ}
    (h' : (addr' + 1) / 2 = addr + 1) : readSet b site addr' 0 ⊆ readSet b site addr step := by
  rintro i ⟨h₁, h₂, k, hk, -⟩
  refine ⟨h₁, h₂, k + 1, ?_, fun h => absurd h k.succ_ne_zero⟩
  rw [pow_succ, ← Nat.div_div_eq_div_mul, hk, h']

private lemma disjoint_eventSet_readSet_succ (b : ForkBranch) (site addr step : ℕ) :
    Disjoint (eventSet b site addr step) (readSet b site addr (step + 1)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨c, rfl⟩ ⟨-, -, k, hk, hs⟩
  simp only at hk hs
  rcases Nat.eq_zero_or_pos k with rfl | hpos
  · exact absurd (hs rfl) (by omega)
  · have : (addr + 1) / 2 ^ k < addr + 1 :=
      Nat.div_lt_self (by omega) (Nat.one_lt_two_pow hpos.ne')
    omega

private lemma disjoint_eventSet_readSet_child (b : ForkBranch) (site addr step : ℕ) {addr' : ℕ}
    (h' : addr < addr') : Disjoint (eventSet b site addr step) (readSet b site addr' 0) := by
  rw [Set.disjoint_left]
  rintro _ ⟨c, rfl⟩ ⟨-, -, k, hk, -⟩
  simp only at hk
  have := Nat.div_le_self (addr + 1) (2 ^ k)
  omega

/-- The two lineages of an insertion read disjoint parts of the noise. -/
private lemma disjoint_readSet_children (b : ForkBranch) (site addr : ℕ) :
    Disjoint (readSet b site (2 * addr + 1) 0) (readSet b site (2 * addr + 2) 0) := by
  rw [Set.disjoint_left]
  rintro i ⟨-, -, k, hk, -⟩ ⟨-, -, j, hj, -⟩
  have key : ∀ n k j : ℕ, k < j → n / 2 ^ j ≤ n / 2 ^ k / 2 := by
    intro n k j hkj
    rw [Nat.div_div_eq_div_mul, ← pow_succ]
    exact Nat.div_le_div_left (Nat.pow_le_pow_right two_pos hkj) (by positivity)
  rcases lt_trichotomy k j with h | rfl | h
  · have := key (i.2.2.1 + 1) k j h
    omega
  · omega
  · have := key (i.2.2.1 + 1) j k h
    omega

/-! ### Functionals of the truncated recursion -/

variable {b : ForkBranch} {site : ℕ} {nu mu lam : ℝ}

/-- The truncated recursion with values in `α`: an unresolved site of state `s` with time `τ` left
gives `z τ s`, a surviving one `z 0 s` and a deleted one `d`; `φ` acts at each substitution, and
`op` joins the two lineages of an insertion. -/
private noncomputable def siteFold {α : Type} (z : ℝ → Bool → α) (φ : α → α) (d : α)
    (op : α → α → α) (u : IndelNoise) (b : ForkBranch) (site : ℕ) (nu mu lam : ℝ) :
    ℕ → ℝ → Bool → ℕ → ℕ → α
  | 0, t, s, _, _ => z t s
  | f + 1, t, s, addr, step =>
      oneEvent (fun c => u (b, site, addr, step, c)) nu mu lam t (z 0 s) (fun _ => d)
        (fun τ => φ (siteFold z φ d op u b site nu mu lam f τ (!s) addr (step + 1)))
        (fun s' τ => op (siteFold z φ d op u b site nu mu lam f τ s (2 * addr + 1) 0)
          (siteFold z φ d op u b site nu mu lam f τ s' (2 * addr + 2) 0))

private lemma truncatedSiteDescs_eq_siteFold (u : IndelNoise) (f : ℕ) :
    ∀ (t : ℝ) (s : Bool) (addr step : ℕ),
      truncatedSiteDescs u b site nu mu lam t s addr step f =
        siteFold (fun _ s => [s]) id [] (· ++ ·) u b site nu mu lam f t s addr step := by
  induction f with
  | zero => intro t s addr step; rfl
  | succ f ih =>
    intro t s addr step
    simp only [truncatedSiteDescs, siteFold, oneEvent, ih, id]

private lemma dependsOn_siteFold {α : Type} (z : ℝ → Bool → α) (φ : α → α) (d : α)
    (op : α → α → α) (f : ℕ) : ∀ (t : ℝ) (s : Bool) (addr step : ℕ),
      DependsOn (fun u => siteFold z φ d op u b site nu mu lam f t s addr step)
        (readSet b site addr step) := by
  induction f with
  | zero => intro t s addr step u v _; rfl
  | succ f ih =>
    intro t s addr step u v huv
    have h₀ : (fun c => u (b, site, addr, step, c)) = fun c => v (b, site, addr, step, c) :=
      funext fun c => huv _ (eventSet_subset_readSet _ _ _ _ ⟨c, rfl⟩)
    have h₁ : ∀ τ s', siteFold z φ d op u b site nu mu lam f τ s' addr (step + 1) =
        siteFold z φ d op v b site nu mu lam f τ s' addr (step + 1) := fun τ s' =>
      ih τ s' addr (step + 1) fun i hi => huv i (readSet_succ_subset _ _ _ _ hi)
    have h₂ : ∀ τ s' {addr'}, (addr' + 1) / 2 = addr + 1 →
        siteFold z φ d op u b site nu mu lam f τ s' addr' 0 =
          siteFold z φ d op v b site nu mu lam f τ s' addr' 0 := fun τ s' addr' h =>
      ih τ s' addr' 0 fun i hi => huv i (readSet_child_subset _ _ _ _ h hi)
    simp only [siteFold, h₀, h₁, h₂ _ _ (show (2 * addr + 1 + 1) / 2 = addr + 1 by omega),
      h₂ _ _ (show (2 * addr + 2 + 1) / 2 = addr + 1 by omega)]

private lemma dependsOn_siteFold_next {α : Type} (z : ℝ → Bool → α) (φ : α → α) (d : α)
    (op : α → α → α) (f : ℕ) (τ : ℝ) (s : Bool) (addr step : ℕ) :
    DependsOn (fun u => siteFold z φ d op u b site nu mu lam f τ s addr (step + 1))
      (eventSet b site addr step)ᶜ :=
  (dependsOn_siteFold z φ d op f τ s addr (step + 1)).mono
    (disjoint_eventSet_readSet_succ b site addr step).subset_compl_left

private lemma dependsOn_siteFold_child {α : Type} (z : ℝ → Bool → α) (φ : α → α) (d : α)
    (op : α → α → α) (f : ℕ) (τ : ℝ) (s : Bool) (addr step : ℕ) {addr' : ℕ} (h : addr < addr') :
    DependsOn (fun u => siteFold z φ d op u b site nu mu lam f τ s addr' 0)
      (eventSet b site addr step)ᶜ :=
  (dependsOn_siteFold z φ d op f τ s addr' 0).mono
    (disjoint_eventSet_readSet_child b site addr step h).subset_compl_left

/-- The descendants of a site read only the noise of that site. -/
private lemma dependsOn_siteDescs (t : ℝ) (s : Bool) :
    DependsOn (fun u => siteDescs u b site nu mu lam t s 0 0)
      {i : Coord | i.1 = b ∧ i.2.1 = site} := by
  intro u v huv
  have h : truncatedSiteDescs u b site nu mu lam t s 0 0 =
      truncatedSiteDescs v b site nu mu lam t s 0 0 := funext fun f => by
    rw [truncatedSiteDescs_eq_siteFold, truncatedSiteDescs_eq_siteFold]
    exact dependsOn_siteFold _ _ _ _ f t s 0 0 fun i hi => huv i ⟨hi.1, hi.2.1⟩
  change siteDescs u b site nu mu lam t s 0 0 = siteDescs v b site nu mu lam t s 0 0
  unfold siteDescs
  rw [h]

/-- Joint measurability in the time and the noise. -/
private lemma measurable_siteFold {z : ℝ → Bool → ℝ} (hz : ∀ s, Measurable fun τ => z τ s)
    {φ : ℝ → ℝ} (hφ : Measurable φ) (d : ℝ) (f : ℕ) : ∀ (s : Bool) (addr step : ℕ),
      Measurable fun p : ℝ × IndelNoise =>
        siteFold z φ d (· + ·) p.2 b site nu mu lam f p.1 s addr step := by
  induction f with
  | zero => intro s addr step; exact (hz s).comp measurable_fst
  | succ f ih =>
    intro s addr step
    have hu : ∀ c, Measurable fun p : ℝ × IndelNoise => p.2 (b, site, addr, step, c) :=
      fun c => measurable_snd.eval
    have hc : ∀ (c : Fin 4) (r : ℝ), Measurable fun p : ℝ × IndelNoise =>
        expClock (p.2 (b, site, addr, step, c)) r p.1 := fun c r =>
      (measurable_expClock r).comp ((hu c).prodMk measurable_fst)
    have hdt := (hc 0 nu).min ((hc 1 mu).min (hc 2 lam))
    have hrec := fun s' addr' step' =>
      (ih s' addr' step').comp ((measurable_fst.sub hdt).prodMk measurable_snd)
    simp only [siteFold, oneEvent]
    refine Measurable.ite (measurableSet_lt measurable_fst hdt) measurable_const ?_
    refine Measurable.ite ((measurableSet_le (hc 0 nu) (hc 1 mu)).inter
      (measurableSet_le (hc 0 nu) (hc 2 lam))) (hφ.comp (hrec _ _ _)) ?_
    refine Measurable.ite (measurableSet_le (hc 1 mu) (hc 2 lam)) measurable_const ?_
    refine (hrec _ _ _).add ?_
    exact measurable_coin
      (fun s' (p : ℝ × IndelNoise) => siteFold z φ d (· + ·) p.2 b site nu mu lam f
        (p.1 - min (expClock (p.2 (b, site, addr, step, 0)) nu p.1)
          (min (expClock (p.2 (b, site, addr, step, 1)) mu p.1)
            (expClock (p.2 (b, site, addr, step, 2)) lam p.1))) s' (2 * addr + 2) 0)
      (fun s' => hrec s' _ _) (hu 3)

/-- One plus the number of substitutions and insertions that the truncated recursion meets. -/
private noncomputable def eventCount (u : IndelNoise) (b : ForkBranch) (site : ℕ)
    (nu mu lam : ℝ) : ℕ → ℝ → Bool → ℕ → ℕ → ℝ :=
  siteFold (fun _ _ => 1) (1 + ·) 1 (· + ·) u b site nu mu lam

/-- The sum of `w 0 s` over the resolved survivors, of state `s`, and of `w τ s` over the
unresolved sites, of state `s` with time `τ` left. -/
private noncomputable def siteSum (w : ℝ → Bool → ℝ) (u : IndelNoise) (b : ForkBranch) (site : ℕ)
    (nu mu lam : ℝ) : ℕ → ℝ → Bool → ℕ → ℕ → ℝ :=
  siteFold w id 0 (· + ·) u b site nu mu lam

/-! ### Resolution of the recursion -/

variable {u : IndelNoise}

private lemma one_le_eventCount (f : ℕ) : ∀ {t : ℝ}, 0 ≤ t → ∀ (s : Bool) (addr step : ℕ),
    1 ≤ eventCount u b site nu mu lam f t s addr step := by
  unfold eventCount
  induction f with
  | zero => intro t _ s addr step; exact le_rfl
  | succ f ih =>
    intro t ht s addr step
    rcases oneEvent_cases (fun c => u (b, site, addr, step, c)) nu mu lam ht with
      h | ⟨τ, hτ, h⟩ | ⟨τ, hτ, h⟩ | ⟨s', τ, hτ, h⟩ <;> simp only [siteFold, h]
    · exact le_rfl
    · linarith [ih hτ.1 (!s) addr (step + 1)]
    · exact le_rfl
    · linarith [ih hτ.1 s (2 * addr + 1) 0, ih hτ.1 s' (2 * addr + 2) 0]

private lemma eventCount_le_succ (f : ℕ) : ∀ {t : ℝ}, 0 ≤ t → ∀ (s : Bool) (addr step : ℕ),
    eventCount u b site nu mu lam f t s addr step ≤
      eventCount u b site nu mu lam (f + 1) t s addr step := by
  induction f with
  | zero => intro t ht s addr step; exact one_le_eventCount 1 ht s addr step
  | succ f ih =>
    intro t ht s addr step
    unfold eventCount at ih ⊢
    rw [siteFold, siteFold]
    rcases oneEvent_cases (fun c => u (b, site, addr, step, c)) nu mu lam ht with
      h | ⟨τ, hτ, h⟩ | ⟨τ, hτ, h⟩ | ⟨s', τ, hτ, h⟩ <;> simp only [h]
    · exact le_rfl
    · exact add_le_add_right (ih hτ.1 (!s) addr (step + 1)) 1
    · exact le_rfl
    · exact add_le_add (ih hτ.1 s (2 * addr + 1) 0) (ih hτ.1 s' (2 * addr + 2) 0)

private lemma eventCount_le_two_pow (f : ℕ) : ∀ {t : ℝ}, 0 ≤ t → ∀ (s : Bool) (addr step : ℕ),
    eventCount u b site nu mu lam f t s addr step ≤ 2 ^ f := by
  unfold eventCount
  induction f with
  | zero => intro t _ s addr step; simp [siteFold]
  | succ f ih =>
    intro t ht s addr step
    have h1 : (1 : ℝ) ≤ 2 ^ f := one_le_pow₀ one_le_two
    rw [pow_succ]
    rcases oneEvent_cases (fun c => u (b, site, addr, step, c)) nu mu lam ht with
      h | ⟨τ, hτ, h⟩ | ⟨τ, hτ, h⟩ | ⟨s', τ, hτ, h⟩ <;> simp only [siteFold, h]
    · linarith
    · linarith [ih hτ.1 (!s) addr (step + 1)]
    · linarith
    · linarith [ih hτ.1 s (2 * addr + 1) 0, ih hτ.1 s' (2 * addr + 2) 0]

private lemma abs_siteSum_le {w : ℝ → Bool → ℝ} {C t₀ : ℝ}
    (hw : ∀ τ ∈ Icc 0 t₀, ∀ s, |w τ s| ≤ C) (f : ℕ) :
    ∀ {t : ℝ}, t ∈ Icc 0 t₀ → ∀ (s : Bool) (addr step : ℕ),
      |siteSum w u b site nu mu lam f t s addr step| ≤
        C * eventCount u b site nu mu lam f t s addr step := by
  unfold siteSum
  induction f with
  | zero => intro t ht s addr step; simpa [siteFold, eventCount] using hw t ht s
  | succ f ih =>
    intro t ht s addr step
    have h0 : (0 : ℝ) ∈ Icc 0 t₀ := ⟨le_rfl, ht.1.trans ht.2⟩
    have hC : 0 ≤ C := (abs_nonneg _).trans (hw 0 h0 s)
    unfold eventCount at ih ⊢
    rw [siteFold, siteFold]
    rcases oneEvent_cases (fun c => u (b, site, addr, step, c)) nu mu lam ht.1 with
      h | ⟨τ, hτ, h⟩ | ⟨τ, hτ, h⟩ | ⟨s', τ, hτ, h⟩ <;> simp only [h, id]
    · simpa using hw 0 h0 s
    · linarith [ih ⟨hτ.1, hτ.2.trans ht.2⟩ (!s) addr (step + 1)]
    · simpa using hC
    · refine (abs_add_le _ _).trans ?_
      rw [mul_add]
      exact add_le_add (ih ⟨hτ.1, hτ.2.trans ht.2⟩ s (2 * addr + 1) 0)
        (ih ⟨hτ.1, hτ.2.trans ht.2⟩ s' (2 * addr + 2) 0)

/-- Once the fuel reaches the event count, the recursion is resolved: more fuel changes nothing,
and no terminal value enters an additive functional `L`. -/
private lemma resolved_of_eventCount_le {w : ℝ → Bool → ℝ} {L : List Bool → ℝ} (hL₀ : L [] = 0)
    (hL : ∀ l l', L (l ++ l') = L l + L l') (hw : ∀ s, w 0 s = L [s]) (f : ℕ) :
    ∀ {t : ℝ}, 0 ≤ t → ∀ (s : Bool) (addr step : ℕ),
      eventCount u b site nu mu lam f t s addr step ≤ f →
        truncatedSiteDescs u b site nu mu lam t s addr step (f + 1) =
          truncatedSiteDescs u b site nu mu lam t s addr step f ∧
        siteSum w u b site nu mu lam f t s addr step =
          L (truncatedSiteDescs u b site nu mu lam t s addr step f) := by
  simp only [truncatedSiteDescs_eq_siteFold]
  unfold siteSum
  induction f with
  | zero =>
    intro t ht s addr step h
    exact absurd h (by simp [eventCount, siteFold])
  | succ f ih =>
    intro t ht s addr step hf
    have h1 := fun τ (hτ : 0 ≤ τ) (s' : Bool) (addr' step' : ℕ) =>
      one_le_eventCount (u := u) (b := b) (site := site) (nu := nu) (mu := mu) (lam := lam)
        f hτ s' addr' step'
    unfold eventCount at hf ih h1
    rw [siteFold, siteFold, siteFold]
    rw [siteFold] at hf
    push_cast at hf
    rcases oneEvent_cases (fun c => u (b, site, addr, step, c)) nu mu lam ht with
      h | ⟨τ, hτ, h⟩ | ⟨τ, hτ, h⟩ | ⟨s', τ, hτ, h⟩ <;> simp only [h, id] at hf ⊢
    · exact ⟨trivial, hw s⟩
    · exact ih hτ.1 (!s) addr (step + 1) (by linarith)
    · exact ⟨trivial, hL₀.symm⟩
    · obtain ⟨h₁, h₂⟩ := ih hτ.1 s (2 * addr + 1) 0
        (by linarith [h1 τ hτ.1 s' (2 * addr + 2) 0])
      obtain ⟨h₃, h₄⟩ := ih hτ.1 s' (2 * addr + 2) 0
        (by linarith [h1 τ hτ.1 s (2 * addr + 1) 0])
      exact ⟨by rw [h₁, h₃], by rw [hL, h₂, h₄]⟩

/-- An eventually constant truncated recursion has that constant as its descendant list. -/
private lemma siteDescs_eq {t : ℝ} {s : Bool} {addr step N : ℕ} {g : List Bool}
    (h : ∀ f ≥ N, truncatedSiteDescs u b site nu mu lam t s addr step f = g) :
    siteDescs u b site nu mu lam t s addr step = g := by
  have hex : ∃ g, ∃ f₀ : ℕ, ∀ f ≥ f₀,
      truncatedSiteDescs u b site nu mu lam t s addr step f = g := ⟨g, N, h⟩
  obtain ⟨f₀, hf₀⟩ := hex.choose_spec
  unfold siteDescs
  rw [dite_eq_left hex, ← hf₀ (max N f₀) (le_max_right _ _), h _ (le_max_left _ _)]

/-- Where the event counts are bounded, an additive functional of the truncated recursion is
eventually that of the descendant list. -/
private lemma siteSum_eq_of_eventCount_le {w : ℝ → Bool → ℝ} {L : List Bool → ℝ} (hL₀ : L [] = 0)
    (hL : ∀ l l', L (l ++ l') = L l + L l') (hw : ∀ s, w 0 s = L [s]) {t : ℝ} (ht : 0 ≤ t)
    {s : Bool} {addr step N : ℕ} (hN : ∀ f, eventCount u b site nu mu lam f t s addr step ≤ N)
    {f : ℕ} (hf : N ≤ f) :
    siteSum w u b site nu mu lam f t s addr step =
      L (siteDescs u b site nu mu lam t s addr step) := by
  have hres := fun g (hg : N ≤ g) => resolved_of_eventCount_le (u := u) (b := b) (site := site)
    (nu := nu) (mu := mu) (lam := lam) hL₀ hL hw g ht s addr step
      ((hN g).trans (by exact_mod_cast hg))
  have hconst : ∀ g ≥ N, truncatedSiteDescs u b site nu mu lam t s addr step g =
      truncatedSiteDescs u b site nu mu lam t s addr step N := by
    intro g hg
    induction g, hg using Nat.le_induction with
    | base => rfl
    | succ g hg ih => rw [(hres g hg).1, ih]
  rw [(hres f hf).2, siteDescs_eq hconst, hconst f hf]

/-! ### Expectations, one event at a time -/

/-- `integral_oneEvent` for the draws of one event of the recursion. -/
private lemma integral_oneEvent_noise (b : ForkBranch) (site addr step : ℕ) {t : ℝ}
    (hnu : 0 ≤ nu) (hmu : 0 ≤ mu) (hlam : 0 ≤ lam) (ht : 0 ≤ t) {D F : ℝ → ℝ} {G : Bool → ℝ → ℝ}
    (hD : Continuous D) (hF : Continuous F) (hG : ∀ s, Continuous (G s)) {Y : ℝ → ℝ}
    (hY : ∀ τ, HasDerivAt Y (-(nu + mu + lam) * Y τ + nu * F τ + mu * D τ +
      lam * ((G false τ + G true τ) / 2)) τ) :
    Integrable (fun u : IndelNoise =>
      oneEvent (fun c => u (b, site, addr, step, c)) nu mu lam t (Y 0) D F G) noiseLaw ∧
    ∫ u : IndelNoise, oneEvent (fun c => u (b, site, addr, step, c)) nu mu lam t (Y 0) D F G
      ∂noiseLaw = Y t := by
  have hev : MeasurePreserving (fun (u : IndelNoise) (c : Fin 4) => u (b, site, addr, step, c))
      noiseLaw volume := by
    refine ⟨measurable_pi_iff.mpr fun c => measurable_pi_apply _, ?_⟩
    have hinj : Function.Injective fun c : Fin 4 => ((b, site, addr, step, c) : Coord) :=
      fun c c' h => by simpa using h
    rw [noiseLaw, Measure.map_infinitePi_infinitePi_of_inj hinj, Measure.infinitePi_eq_pi,
      volume_pi]
  obtain ⟨hi, hv⟩ := integral_oneEvent hnu hmu hlam ht hD hF hG hY
  refine ⟨hev.integrable_comp_of_integrable hi, ?_⟩
  rw [← hv, ← hev.map_eq,
    integral_map hev.measurable.aemeasurable (hev.map_eq ▸ hi.aestronglyMeasurable)]

/-- The draws of one event are independent of the noise that its outcomes read, so the outcomes
can be replaced by their expectations. -/
private lemma integral_event {Φ : IndelNoise → ℝ} (hΦ : Integrable Φ noiseLaw) {addr step : ℕ}
    {t a : ℝ} {D : ℝ → ℝ} {F : IndelNoise → ℝ → ℝ} {G : IndelNoise → Bool → ℝ → ℝ}
    (hstep : ∀ u, Φ u = oneEvent (fun c => u (b, site, addr, step, c)) nu mu lam t a D (F u) (G u))
    (hF : ∀ τ, DependsOn (fun u => F u τ) (eventSet b site addr step)ᶜ)
    (hG : ∀ s τ, DependsOn (fun u => G u s τ) (eventSet b site addr step)ᶜ) :
    Integrable (fun u => oneEvent (fun c => u (b, site, addr, step, c)) nu mu lam t a D
      (fun τ => ∫ v, F v τ ∂noiseLaw) (fun s τ => ∫ v, G v s τ ∂noiseLaw)) noiseLaw ∧
    ∫ u, Φ u ∂noiseLaw = ∫ u, oneEvent (fun c => u (b, site, addr, step, c)) nu mu lam t a D
      (fun τ => ∫ v, F v τ ∂noiseLaw) (fun s τ => ∫ v, G v s τ ∂noiseLaw) ∂noiseLaw := by
  set E := eventSet b site addr step
  have h : ∀ u v, Φ (splice E u v) =
      oneEvent (fun c => u (b, site, addr, step, c)) nu mu lam t a D (F v) (G v) := by
    intro u v
    have h₁ : (fun c => splice E u v (b, site, addr, step, c)) =
        fun c => u (b, site, addr, step, c) :=
      funext fun c => splice_of_mem u v ⟨c, rfl⟩
    have h₂ : F (splice E u v) = F v :=
      funext fun τ => hF τ fun i hi => splice_of_notMem u v hi
    have h₃ : G (splice E u v) = G v :=
      funext fun s => funext fun τ => hG s τ fun i hi => splice_of_notMem u v hi
    rw [hstep, h₁, h₂, h₃]
  have h' : ∀ u, ∫ v, Φ (splice E u v) ∂noiseLaw =
      oneEvent (fun c => u (b, site, addr, step, c)) nu mu lam t a D
        (fun τ => ∫ v, F v τ ∂noiseLaw) (fun s τ => ∫ v, G v s τ ∂noiseLaw) := by
    intro u
    simp only [h, oneEvent]
    split_ifs <;> simp
  refine ⟨?_, ?_⟩
  · simpa only [h', Function.comp_def] using
      ((measurePreserving_splice E).integrable_comp_of_integrable hΦ).integral_prod_left
  · rw [integral_splice E hΦ]
    simp only [h']

/-- The expectation of a quantity whose outcomes have the expectations `F'` and `G'`. -/
private lemma integral_event_eq (hnu : 0 ≤ nu) (hmu : 0 ≤ mu) (hlam : 0 ≤ lam) {t : ℝ}
    (ht : 0 ≤ t) {Φ : IndelNoise → ℝ} (hΦ : Integrable Φ noiseLaw) {addr step : ℕ} {D : ℝ → ℝ}
    {F : IndelNoise → ℝ → ℝ} {G : IndelNoise → Bool → ℝ → ℝ} {F' : ℝ → ℝ} {G' : Bool → ℝ → ℝ}
    {Y : ℝ → ℝ}
    (hstep : ∀ u, Φ u =
      oneEvent (fun c => u (b, site, addr, step, c)) nu mu lam t (Y 0) D (F u) (G u))
    (hF : ∀ τ, DependsOn (fun u => F u τ) (eventSet b site addr step)ᶜ)
    (hG : ∀ s τ, DependsOn (fun u => G u s τ) (eventSet b site addr step)ᶜ)
    (hD : Continuous D) (hF'c : Continuous F') (hG'c : ∀ s, Continuous (G' s))
    (hF' : ∀ τ ∈ Icc 0 t, ∫ v, F v τ ∂noiseLaw = F' τ)
    (hG' : ∀ s, ∀ τ ∈ Icc 0 t, ∫ v, G v s τ ∂noiseLaw = G' s τ)
    (hY : ∀ τ, HasDerivAt Y (-(nu + mu + lam) * Y τ + nu * F' τ + mu * D τ +
      lam * ((G' false τ + G' true τ) / 2)) τ) :
    ∫ u, Φ u ∂noiseLaw = Y t := by
  rw [(integral_event hΦ hstep hF hG).2,
    ← (integral_oneEvent_noise b site addr step hnu hmu hlam ht hD hF'c hG'c hY).2]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  rcases oneEvent_cases (fun c => u (b, site, addr, step, c)) nu mu lam ht with
    h | ⟨τ, hτ, h⟩ | ⟨τ, hτ, h⟩ | ⟨s', τ, hτ, h⟩ <;> simp only [h]
  · exact hF' τ hτ
  · exact hG' s' τ hτ

/-- An upper bound for the expectation of a quantity whose outcomes have expectations at most
`F'`, `D'` and `G'`. -/
private lemma integral_event_le (hnu : 0 ≤ nu) (hmu : 0 ≤ mu) (hlam : 0 ≤ lam) {t : ℝ}
    (ht : 0 ≤ t) {Φ : IndelNoise → ℝ} (hΦ : Integrable Φ noiseLaw) {addr step : ℕ} {a : ℝ}
    {D D' : ℝ → ℝ} {F : IndelNoise → ℝ → ℝ} {G : IndelNoise → Bool → ℝ → ℝ} {F' : ℝ → ℝ}
    {G' : Bool → ℝ → ℝ} {Y : ℝ → ℝ}
    (hstep : ∀ u, Φ u = oneEvent (fun c => u (b, site, addr, step, c)) nu mu lam t a D (F u) (G u))
    (hF : ∀ τ, DependsOn (fun u => F u τ) (eventSet b site addr step)ᶜ)
    (hG : ∀ s τ, DependsOn (fun u => G u s τ) (eventSet b site addr step)ᶜ)
    (hD'c : Continuous D') (hF'c : Continuous F') (hG'c : ∀ s, Continuous (G' s))
    (ha : a ≤ Y 0) (hD' : ∀ τ ∈ Icc 0 t, D τ ≤ D' τ)
    (hF' : ∀ τ ∈ Icc 0 t, ∫ v, F v τ ∂noiseLaw ≤ F' τ)
    (hG' : ∀ s, ∀ τ ∈ Icc 0 t, ∫ v, G v s τ ∂noiseLaw ≤ G' s τ)
    (hY : ∀ τ, HasDerivAt Y (-(nu + mu + lam) * Y τ + nu * F' τ + mu * D' τ +
      lam * ((G' false τ + G' true τ) / 2)) τ) :
    ∫ u, Φ u ∂noiseLaw ≤ Y t := by
  obtain ⟨hi, hv⟩ := integral_oneEvent_noise b site addr step hnu hmu hlam ht hD'c hF'c hG'c hY
  obtain ⟨hΦi, hΦv⟩ := integral_event hΦ hstep hF hG
  rw [hΦv, ← hv]
  refine integral_mono hΦi hi fun u => ?_
  simp only
  rcases oneEvent_cases (fun c => u (b, site, addr, step, c)) nu mu lam ht with
    h | ⟨τ, hτ, h⟩ | ⟨τ, hτ, h⟩ | ⟨s', τ, hτ, h⟩ <;> simp only [h]
  · exact ha
  · exact hF' τ hτ
  · exact hD' τ hτ
  · exact hG' s' τ hτ

private lemma measurable_siteSum {w : ℝ → Bool → ℝ} (hw : ∀ s, Continuous fun τ => w τ s) (f : ℕ)
    (t : ℝ) (s : Bool) (addr step : ℕ) :
    Measurable fun u => siteSum w u b site nu mu lam f t s addr step :=
  (measurable_siteFold (fun s => (hw s).measurable) measurable_id 0 f s addr step).comp
    (measurable_const.prodMk measurable_id)

private lemma measurable_eventCount (f : ℕ) (t : ℝ) (s : Bool) (addr step : ℕ) :
    Measurable fun u => eventCount u b site nu mu lam f t s addr step :=
  (measurable_siteFold (fun _ => measurable_const) (measurable_const.add measurable_id) 1 f s addr
    step).comp (measurable_const.prodMk measurable_id)

/-- Terminal values are bounded up to the horizon. -/
private lemma exists_abs_le {w : ℝ → Bool → ℝ} (hw : ∀ s, Continuous fun τ => w τ s) (t : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ τ ∈ Icc 0 t, ∀ s, |w τ s| ≤ C := by
  obtain ⟨C₀, h₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hw false).continuousOn (s := Icc 0 t))
  obtain ⟨C₁, h₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hw true).continuousOn (s := Icc 0 t))
  refine ⟨max 0 (max C₀ C₁), le_max_left _ _, fun τ hτ s => ?_⟩
  cases s
  · exact (h₀ τ hτ).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (h₁ τ hτ).trans ((le_max_right _ _).trans (le_max_right _ _))

/-- For each fuel, an additive functional is bounded. -/
private lemma memLp_siteSum {w : ℝ → Bool → ℝ} (hw : ∀ s, Continuous fun τ => w τ s) (f : ℕ)
    {t : ℝ} (ht : 0 ≤ t) (s : Bool) (addr step : ℕ) (p : ℝ≥0∞) :
    MemLp (fun u => siteSum w u b site nu mu lam f t s addr step) p noiseLaw := by
  obtain ⟨C, hC, h⟩ := exists_abs_le hw t
  exact MemLp.of_bound (measurable_siteSum hw f t s addr step).aestronglyMeasurable (C * 2 ^ f)
    (ae_of_all _ fun u => (abs_siteSum_le h f ⟨ht, le_rfl⟩ s addr step).trans
      (mul_le_mul_of_nonneg_left (eventCount_le_two_pow f ht s addr step) hC))

private lemma integrable_eventCount_sq (f : ℕ) {t : ℝ} (ht : 0 ≤ t) (s : Bool) (addr step : ℕ) :
    Integrable (fun u => eventCount u b site nu mu lam f t s addr step ^ 2) noiseLaw :=
  (MemLp.of_bound (measurable_eventCount f t s addr step).aestronglyMeasurable (2 ^ f)
    (ae_of_all _ fun u => by
      rw [Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans (one_le_eventCount f ht s addr step))]
      exact eventCount_le_two_pow f ht s addr step)).integrable_sq

/-- The mean square of the event count is bounded, uniformly in the fuel. -/
private lemma integral_eventCount_sq_le (hnu : 0 ≤ nu) (hmu : 0 ≤ mu) (hlam : 0 ≤ lam) (f : ℕ) :
    ∀ {t : ℝ}, 0 ≤ t → ∀ (s : Bool) (addr step : ℕ),
      ∫ u, eventCount u b site nu mu lam f t s addr step ^ 2 ∂noiseLaw ≤
        Real.exp (3 * (nu + lam) * t) := by
  induction f with
  | zero =>
    intro t ht s addr step
    simpa [eventCount, siteFold] using
      (Real.one_le_exp (by positivity) : 1 ≤ Real.exp (3 * (nu + lam) * t))
  | succ f ih =>
    intro t ht s addr step
    have hexp : Continuous fun τ => Real.exp (3 * (nu + lam) * τ) := by fun_prop
    refine integral_event_le (b := b) (site := site) (addr := addr) (step := step)
      (F := fun u τ => (1 + eventCount u b site nu mu lam f τ (!s) addr (step + 1)) ^ 2)
      (G := fun u s' τ => (eventCount u b site nu mu lam f τ s (2 * addr + 1) 0 +
        eventCount u b site nu mu lam f τ s' (2 * addr + 2) 0) ^ 2)
      (a := 1) (D := fun _ => 1) (D' := fun τ => Real.exp (3 * (nu + lam) * τ))
      (F' := fun τ => 4 * Real.exp (3 * (nu + lam) * τ))
      (G' := fun _ τ => 4 * Real.exp (3 * (nu + lam) * τ))
      (Y := fun τ => Real.exp (3 * (nu + lam) * τ))
      hnu hmu hlam ht (integrable_eventCount_sq (f + 1) ht s addr step) (fun u => ?_)
      (fun τ u v h => ?_) (fun s' τ u v h => ?_) hexp (hexp.const_mul 4) (fun _ => hexp.const_mul 4)
      (by simp) (fun τ hτ => Real.one_le_exp (by have := hτ.1; positivity)) (fun τ hτ => ?_)
      (fun s' τ hτ => ?_) (fun τ => ?_)
    · unfold eventCount
      rw [siteFold]
      rcases oneEvent_cases (fun c => u (b, site, addr, step, c)) nu mu lam ht with
        h | ⟨τ, hτ, h⟩ | ⟨τ, hτ, h⟩ | ⟨s', τ, hτ, h⟩ <;> simp only [h, one_pow]
    · exact congrArg (fun y : ℝ => (1 + y) ^ 2)
        (dependsOn_siteFold_next _ _ _ _ f τ (!s) addr step h)
    · exact congrArg₂ (fun y y' : ℝ => (y + y') ^ 2)
        (dependsOn_siteFold_child _ _ _ _ f τ s addr step (by omega) h)
        (dependsOn_siteFold_child _ _ _ _ f τ s' addr step (by omega) h)
    · calc
        _ ≤ ∫ u, 4 * eventCount u b site nu mu lam f τ (!s) addr (step + 1) ^ 2 ∂noiseLaw := by
          refine integral_mono_of_nonneg (ae_of_all _ fun u => sq_nonneg _)
            ((integrable_eventCount_sq f hτ.1 (!s) addr (step + 1)).const_mul 4)
            (ae_of_all _ fun u => ?_)
          have := one_le_eventCount (u := u) (b := b) (site := site) (nu := nu) (mu := mu)
            (lam := lam) f hτ.1 (!s) addr (step + 1)
          simp only
          nlinarith
        _ ≤ _ := by
          rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left (ih hτ.1 (!s) addr (step + 1)) (by norm_num)
    · have h₁ := (integrable_eventCount_sq (b := b) (site := site) (nu := nu) (mu := mu)
        (lam := lam) f hτ.1 s (2 * addr + 1) 0).const_mul 2
      have h₂ := (integrable_eventCount_sq (b := b) (site := site) (nu := nu) (mu := mu)
        (lam := lam) f hτ.1 s' (2 * addr + 2) 0).const_mul 2
      calc
        _ ≤ ∫ u, (2 * eventCount u b site nu mu lam f τ s (2 * addr + 1) 0 ^ 2 +
              2 * eventCount u b site nu mu lam f τ s' (2 * addr + 2) 0 ^ 2) ∂noiseLaw := by
          refine integral_mono_of_nonneg (ae_of_all _ fun u => sq_nonneg _) (h₁.add h₂)
            (ae_of_all _ fun u => ?_)
          simp only
          nlinarith [sq_nonneg (eventCount u b site nu mu lam f τ s (2 * addr + 1) 0 -
            eventCount u b site nu mu lam f τ s' (2 * addr + 2) 0)]
        _ ≤ _ := by
          rw [integral_add h₁ h₂, integral_const_mul, integral_const_mul]
          linarith [ih hτ.1 s (2 * addr + 1) 0, ih hτ.1 s' (2 * addr + 2) 0]
    · refine ((hasDerivAt_id τ).const_mul (3 * (nu + lam))).exp.congr_deriv ?_
      simp only [id]
      ring

/-- If the terminal values `w` solve the first-event equation, the additive functional has mean
`w t s` for every fuel. -/
private lemma integral_siteSum (hnu : 0 ≤ nu) (hmu : 0 ≤ mu) (hlam : 0 ≤ lam) {w : ℝ → Bool → ℝ}
    (hw : ∀ s τ, HasDerivAt (fun τ => w τ s) (-(nu + mu + lam) * w τ s + nu * w τ (!s) +
      lam * (((w τ s + w τ false) + (w τ s + w τ true)) / 2)) τ) (f : ℕ) :
    ∀ {t : ℝ}, 0 ≤ t → ∀ (s : Bool) (addr step : ℕ),
      ∫ u, siteSum w u b site nu mu lam f t s addr step ∂noiseLaw = w t s := by
  have hwc : ∀ s, Continuous fun τ => w τ s := fun s =>
    continuous_iff_continuousAt.mpr fun τ => (hw s τ).continuousAt
  induction f with
  | zero => intro t _ s addr step; simp [siteSum, siteFold]
  | succ f ih =>
    intro t ht s addr step
    have hi : ∀ (g : ℕ) {τ : ℝ}, 0 ≤ τ → ∀ (s : Bool) (addr step : ℕ), Integrable
        (fun u => siteSum w u b site nu mu lam g τ s addr step) noiseLaw :=
      fun g _ hτ s addr step => memLp_one_iff_integrable.mp (memLp_siteSum hwc g hτ s addr step 1)
    refine integral_event_eq (b := b) (site := site) (addr := addr) (step := step)
      (F := fun u τ => siteSum w u b site nu mu lam f τ (!s) addr (step + 1))
      (G := fun u s' τ => siteSum w u b site nu mu lam f τ s (2 * addr + 1) 0 +
        siteSum w u b site nu mu lam f τ s' (2 * addr + 2) 0)
      (D := fun _ => 0) (F' := fun τ => w τ (!s)) (G' := fun s' τ => w τ s + w τ s')
      (Y := fun τ => w τ s) hnu hmu hlam ht (hi (f + 1) ht s addr step) (fun u => rfl)
      (fun τ u v h => dependsOn_siteFold_next _ _ _ _ f τ (!s) addr step h)
      (fun s' τ u v h => congrArg₂ (· + ·)
        (dependsOn_siteFold_child _ _ _ _ f τ s addr step (by omega) h)
        (dependsOn_siteFold_child _ _ _ _ f τ s' addr step (by omega) h))
      continuous_const (hwc _) (fun s' => (hwc s).add (hwc s')) (fun τ hτ => ih hτ.1 _ _ _)
      (fun s' τ hτ => ?_) (fun τ => (hw s τ).congr_deriv (by ring))
    rw [integral_add (hi f hτ.1 _ _ _) (hi f hτ.1 _ _ _), ih hτ.1, ih hτ.1]

/-- If `w` and `p = w ^ 2 + v` solve the first-event equations of a mean and of a mean square,
then the squared functional with terminal values `w`, plus the functional with terminal values
`v`, has mean `p t s` for every fuel; `v` is the variance left in an unresolved site. -/
private lemma integral_siteSum_sq (hnu : 0 ≤ nu) (hmu : 0 ≤ mu) (hlam : 0 ≤ lam)
    {w v p : ℝ → Bool → ℝ}
    (hw : ∀ s τ, HasDerivAt (fun τ => w τ s) (-(nu + mu + lam) * w τ s + nu * w τ (!s) +
      lam * (((w τ s + w τ false) + (w τ s + w τ true)) / 2)) τ)
    (hvc : ∀ s, Continuous fun τ => v τ s) (hpwv : ∀ τ s, p τ s = w τ s ^ 2 + v τ s)
    (hp : ∀ s τ, HasDerivAt (fun τ => p τ s) (-(nu + mu + lam) * p τ s + nu * p τ (!s) +
      lam * (((p τ s + p τ false + 2 * (w τ s * w τ false)) +
        (p τ s + p τ true + 2 * (w τ s * w τ true))) / 2)) τ) (f : ℕ) :
    ∀ {t : ℝ}, 0 ≤ t → ∀ (s : Bool) (addr step : ℕ),
      ∫ u, (siteSum w u b site nu mu lam f t s addr step ^ 2 +
        siteSum v u b site nu mu lam f t s addr step) ∂noiseLaw = p t s := by
  have hwc : ∀ s, Continuous fun τ => w τ s := fun s =>
    continuous_iff_continuousAt.mpr fun τ => (hw s τ).continuousAt
  have hpc : ∀ s, Continuous fun τ => p τ s := fun s =>
    continuous_iff_continuousAt.mpr fun τ => (hp s τ).continuousAt
  induction f with
  | zero => intro t _ s addr step; simp [siteSum, siteFold, hpwv]
  | succ f ih =>
    intro t ht s addr step
    have hi : ∀ (g : ℕ) {τ : ℝ}, 0 ≤ τ → ∀ (s : Bool) (addr step : ℕ), Integrable
        (fun u => siteSum w u b site nu mu lam g τ s addr step ^ 2 +
          siteSum v u b site nu mu lam g τ s addr step) noiseLaw :=
      fun g _ hτ s addr step => (memLp_siteSum hwc g hτ s addr step 2).integrable_sq.add
        (memLp_one_iff_integrable.mp (memLp_siteSum hvc g hτ s addr step 1))
    refine integral_event_eq (b := b) (site := site) (addr := addr) (step := step)
      (F := fun u τ => siteSum w u b site nu mu lam f τ (!s) addr (step + 1) ^ 2 +
        siteSum v u b site nu mu lam f τ (!s) addr (step + 1))
      (G := fun u s' τ => (siteSum w u b site nu mu lam f τ s (2 * addr + 1) 0 +
        siteSum w u b site nu mu lam f τ s' (2 * addr + 2) 0) ^ 2 +
        (siteSum v u b site nu mu lam f τ s (2 * addr + 1) 0 +
          siteSum v u b site nu mu lam f τ s' (2 * addr + 2) 0))
      (D := fun _ => 0) (F' := fun τ => p τ (!s))
      (G' := fun s' τ => p τ s + p τ s' + 2 * (w τ s * w τ s'))
      (Y := fun τ => p τ s) hnu hmu hlam ht (hi (f + 1) ht s addr step) (fun u => ?_)
      (fun τ u u' h => ?_) (fun s' τ u u' h => ?_) continuous_const (hpc _)
      (fun s' => ((hpc s).add (hpc s')).add (((hwc s).mul (hwc s')).const_mul 2))
      (fun τ hτ => ih hτ.1 _ _ _) (fun s' τ hτ => ?_)
      (fun τ => (hp s τ).congr_deriv (by ring))
    · unfold siteSum
      rw [siteFold, siteFold]
      rcases oneEvent_cases (fun c => u (b, site, addr, step, c)) nu mu lam ht with
        h | ⟨τ, hτ, h⟩ | ⟨τ, hτ, h⟩ | ⟨s', τ, hτ, h⟩ <;> simp [h, hpwv]
    · exact congrArg₂ (fun y y' : ℝ => y ^ 2 + y')
        (dependsOn_siteFold_next _ _ _ _ f τ (!s) addr step h)
        (dependsOn_siteFold_next _ _ _ _ f τ (!s) addr step h)
    · have h₁ : ∀ (y : ℝ → Bool → ℝ) (s₁ : Bool) {addr' : ℕ}, addr < addr' →
          siteSum y u b site nu mu lam f τ s₁ addr' 0 =
            siteSum y u' b site nu mu lam f τ s₁ addr' 0 := fun y s₁ addr' h' =>
        dependsOn_siteFold_child _ _ _ _ f τ s₁ addr step h' h
      simp only [h₁ _ _ (show addr < 2 * addr + 1 by omega),
        h₁ _ _ (show addr < 2 * addr + 2 by omega)]
    · -- the two lineages of an insertion are independent
      have hcross : ∫ u, siteSum w u b site nu mu lam f τ s (2 * addr + 1) 0 *
          siteSum w u b site nu mu lam f τ s' (2 * addr + 2) 0 ∂noiseLaw = w τ s * w τ s' := by
        have hd : ∀ (s₁ : Bool) (addr' : ℕ),
            DependsOn (fun u => siteSum w u b site nu mu lam f τ s₁ addr' 0)
              (readSet b site addr' 0) := fun s₁ addr' => dependsOn_siteFold _ _ _ _ f τ s₁ addr' 0
        rw [integral_mul_of_dependsOn (disjoint_readSet_children b site addr)
          (hd s _) (hd s' _) (measurable_siteSum hwc f τ s _ _).aestronglyMeasurable
          (measurable_siteSum hwc f τ s' _ _).aestronglyMeasurable,
          integral_siteSum hnu hmu hlam hw f hτ.1, integral_siteSum hnu hmu hlam hw f hτ.1]
      have hcrossi : Integrable (fun u => siteSum w u b site nu mu lam f τ s (2 * addr + 1) 0 *
          siteSum w u b site nu mu lam f τ s' (2 * addr + 2) 0) noiseLaw :=
        (memLp_siteSum hwc f hτ.1 s _ _ 2).integrable_mul (memLp_siteSum hwc f hτ.1 s' _ _ 2)
      have hsplit : ∀ u, (siteSum w u b site nu mu lam f τ s (2 * addr + 1) 0 +
          siteSum w u b site nu mu lam f τ s' (2 * addr + 2) 0) ^ 2 +
          (siteSum v u b site nu mu lam f τ s (2 * addr + 1) 0 +
            siteSum v u b site nu mu lam f τ s' (2 * addr + 2) 0) =
          ((siteSum w u b site nu mu lam f τ s (2 * addr + 1) 0 ^ 2 +
            siteSum v u b site nu mu lam f τ s (2 * addr + 1) 0) +
          (siteSum w u b site nu mu lam f τ s' (2 * addr + 2) 0 ^ 2 +
            siteSum v u b site nu mu lam f τ s' (2 * addr + 2) 0)) +
          2 * (siteSum w u b site nu mu lam f τ s (2 * addr + 1) 0 *
            siteSum w u b site nu mu lam f τ s' (2 * addr + 2) 0) := fun u => by ring
      simp only [hsplit]
      refine (integral_add ((hi f hτ.1 s (2 * addr + 1) 0).add (hi f hτ.1 s' (2 * addr + 2) 0))
        (hcrossi.const_mul 2)).trans ?_
      rw [integral_add' (hi f hτ.1 _ _ _) (hi f hτ.1 _ _ _), integral_const_mul, hcross, ih hτ.1,
        ih hτ.1]

/-! ### The limit in the fuel -/

/-- One integrable function dominates the squared event counts of every fuel. -/
private lemma exists_dominating_eventCount (hnu : 0 ≤ nu) (hmu : 0 ≤ mu) (hlam : 0 ≤ lam) {t : ℝ}
    (ht : 0 ≤ t) (s : Bool) (addr step : ℕ) :
    ∃ B : IndelNoise → ℝ, Integrable B noiseLaw ∧
      ∀ᵐ u ∂noiseLaw, ∀ f, eventCount u b site nu mu lam f t s addr step ^ 2 ≤ B u := by
  let g : ℕ → IndelNoise → ℝ≥0∞ := fun f u =>
    ENNReal.ofReal (eventCount u b site nu mu lam f t s addr step ^ 2)
  have hgm : ∀ f, Measurable (g f) := fun f =>
    ((measurable_eventCount f t s addr step).pow_const 2).ennreal_ofReal
  have hgmono : Monotone g := monotone_nat_of_le_succ fun f u => ENNReal.ofReal_le_ofReal
    (pow_le_pow_left₀ (zero_le_one.trans (one_le_eventCount f ht s addr step))
      (eventCount_le_succ f ht s addr step) 2)
  have hle : ∫⁻ u, ⨆ f, g f u ∂noiseLaw ≤ ENNReal.ofReal (Real.exp (3 * (nu + lam) * t)) := by
    rw [lintegral_iSup hgm hgmono]
    refine iSup_le fun f => ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_eventCount_sq f ht s addr step)
      (ae_of_all _ fun u => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (integral_eventCount_sq_le hnu hmu hlam f ht s addr step)
  have hfin : ∫⁻ u, ⨆ f, g f u ∂noiseLaw ≠ ∞ := (hle.trans_lt ENNReal.ofReal_lt_top).ne
  have hsm : Measurable fun u => ⨆ f, g f u := Measurable.iSup hgm
  refine ⟨fun u => (⨆ f, g f u).toReal,
    integrable_toReal_of_lintegral_ne_top hsm.aemeasurable hfin, ?_⟩
  filter_upwards [ae_lt_top hsm hfin] with u hu f
  rw [← ENNReal.ofReal_le_iff_le_toReal hu.ne]
  exact le_iSup (fun f => g f u) f

/-- **Single-site moments.** Let `L` be an additive functional of descendant lists, and let `w`
and `p` solve the first-event equations of its mean and of its mean square, started from its
values on one site. Then `L` of the descendants of one site is square integrable, with mean `w t s`
and mean square `p t s`. -/
private lemma siteDescs_moments (hnu : 0 ≤ nu) (hmu : 0 ≤ mu) (hlam : 0 ≤ lam) {L : List Bool → ℝ}
    (hL₀ : L [] = 0) (hL : ∀ l l', L (l ++ l') = L l + L l') {w p : ℝ → Bool → ℝ}
    (hwL : ∀ s, w 0 s = L [s]) (hpL : ∀ s, p 0 s = L [s] ^ 2)
    (hw : ∀ s τ, HasDerivAt (fun τ => w τ s) (-(nu + mu + lam) * w τ s + nu * w τ (!s) +
      lam * (((w τ s + w τ false) + (w τ s + w τ true)) / 2)) τ)
    (hp : ∀ s τ, HasDerivAt (fun τ => p τ s) (-(nu + mu + lam) * p τ s + nu * p τ (!s) +
      lam * (((p τ s + p τ false + 2 * (w τ s * w τ false)) +
        (p τ s + p τ true + 2 * (w τ s * w τ true))) / 2)) τ) {t : ℝ} (ht : 0 ≤ t) (s : Bool) :
    MemLp (fun u => L (siteDescs u b site nu mu lam t s 0 0)) 2 noiseLaw ∧
    ∫ u, L (siteDescs u b site nu mu lam t s 0 0) ∂noiseLaw = w t s ∧
    ∫ u, L (siteDescs u b site nu mu lam t s 0 0) ^ 2 ∂noiseLaw = p t s := by
  let v : ℝ → Bool → ℝ := fun τ s => p τ s - w τ s ^ 2
  have hwc : ∀ s, Continuous fun τ => w τ s := fun s =>
    continuous_iff_continuousAt.mpr fun τ => (hw s τ).continuousAt
  have hvc : ∀ s, Continuous fun τ => v τ s := fun s =>
    (continuous_iff_continuousAt.mpr fun τ => (hp s τ).continuousAt).sub ((hwc s).pow 2)
  obtain ⟨B, hBi, hB⟩ := exists_dominating_eventCount (b := b) (site := site) hnu hmu hlam ht s 0 0
  obtain ⟨C, hC, hwC⟩ := exists_abs_le hwc t
  obtain ⟨K, hK, hvK⟩ := exists_abs_le hvc t
  have hone := fun u f => one_le_eventCount (u := u) (b := b) (site := site) (nu := nu) (mu := mu)
    (lam := lam) f ht s 0 0
  -- off a null set the event counts are bounded, so the functionals are eventually constant
  have hev : ∀ᵐ u ∂noiseLaw, ∃ N : ℕ, ∀ f ≥ N,
      siteSum w u b site nu mu lam f t s 0 0 = L (siteDescs u b site nu mu lam t s 0 0) ∧
      siteSum v u b site nu mu lam f t s 0 0 = 0 := by
    filter_upwards [hB] with u hu
    obtain ⟨N, hN⟩ := exists_nat_ge (B u)
    have hT : ∀ f, eventCount u b site nu mu lam f t s 0 0 ≤ N := fun f => by
      nlinarith [hu f, hone u f]
    exact ⟨N, fun f hf => ⟨siteSum_eq_of_eventCount_le hL₀ hL hwL ht hT hf,
      siteSum_eq_of_eventCount_le (L := fun _ => 0) rfl (fun _ _ => (add_zero 0).symm)
        (fun s => by simp [v, hwL, hpL]) ht hT hf⟩⟩
  have hlim : ∀ᵐ u ∂noiseLaw, Tendsto (fun f => siteSum w u b site nu mu lam f t s 0 0) atTop
      (𝓝 (L (siteDescs u b site nu mu lam t s 0 0))) := by
    filter_upwards [hev] with u ⟨N, hN⟩
    exact tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun f hf => (hN f hf).1.symm⟩)
  have hlim' : ∀ᵐ u ∂noiseLaw, Tendsto (fun f => siteSum w u b site nu mu lam f t s 0 0 ^ 2 +
      siteSum v u b site nu mu lam f t s 0 0) atTop
      (𝓝 (L (siteDescs u b site nu mu lam t s 0 0) ^ 2)) := by
    filter_upwards [hev] with u ⟨N, hN⟩
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun f hf => ?_⟩)
    simp only [(hN f hf).1, (hN f hf).2, add_zero]
  -- the dominating functions
  have hwB : ∀ᵐ u ∂noiseLaw, ∀ f, |siteSum w u b site nu mu lam f t s 0 0| ≤ C * B u ∧
      siteSum w u b site nu mu lam f t s 0 0 ^ 2 ≤ C ^ 2 * B u ∧
      |siteSum v u b site nu mu lam f t s 0 0| ≤ K * B u := by
    filter_upwards [hB] with u hu f
    have hT : eventCount u b site nu mu lam f t s 0 0 ≤ B u := by nlinarith [hu f, hone u f]
    have hw' := abs_siteSum_le (u := u) (b := b) (site := site) (nu := nu) (mu := mu) (lam := lam)
      hwC f ⟨ht, le_rfl⟩ s 0 0
    refine ⟨hw'.trans (mul_le_mul_of_nonneg_left hT hC), ?_,
      (abs_siteSum_le hvK f ⟨ht, le_rfl⟩ s 0 0).trans (mul_le_mul_of_nonneg_left hT hK)⟩
    calc
      _ = |siteSum w u b site nu mu lam f t s 0 0| ^ 2 := (sq_abs _).symm
      _ ≤ (C * eventCount u b site nu mu lam f t s 0 0) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hw' 2
      _ = C ^ 2 * eventCount u b site nu mu lam f t s 0 0 ^ 2 := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (hu f) (sq_nonneg C)
  have hmeas : AEStronglyMeasurable (fun u => L (siteDescs u b site nu mu lam t s 0 0)) noiseLaw :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun f => (measurable_siteSum hwc f t s 0 0).aestronglyMeasurable) hlim
  refine ⟨?_, ?_, ?_⟩
  · rw [memLp_two_iff_integrable_sq hmeas]
    refine (hBi.const_mul (C ^ 2)).mono' (hmeas.pow 2) ?_
    filter_upwards [hev, hwB] with u ⟨N, hN⟩ hu
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← (hN N le_rfl).1]
    exact (hu N).2.1
  · have h := tendsto_integral_of_dominated_convergence (fun u => C * B u)
      (fun f => (measurable_siteSum hwc f t s 0 0).aestronglyMeasurable) (hBi.const_mul C)
      (fun f => by filter_upwards [hwB] with u hu using (hu f).1) hlim
    simp only [integral_siteSum hnu hmu hlam hw _ ht] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  · have h := tendsto_integral_of_dominated_convergence
      (F := fun f u => siteSum w u b site nu mu lam f t s 0 0 ^ 2 +
        siteSum v u b site nu mu lam f t s 0 0) (fun u => C ^ 2 * B u + K * B u)
      (fun f => (((measurable_siteSum hwc f t s 0 0).pow_const 2).add
        (measurable_siteSum hvc f t s 0 0)).aestronglyMeasurable)
      ((hBi.const_mul (C ^ 2)).add (hBi.const_mul K))
      (fun f => by
        filter_upwards [hwB] with u hu
        refine (norm_add_le _ _).trans (add_le_add ?_ (hu f).2.2)
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact (hu f).2.1) hlim'
    simp only [integral_siteSum_sq hnu hmu hlam hw hvc (fun τ s => by simp [v]) hp _ ht] at h
    exact tendsto_nhds_unique h tendsto_const_nhds

/-! ### Length and deviation of the descendants of one site -/

private lemma seqDev_nil : seqDev [] = 0 := by simp [seqDev, stateDeviation]

private lemma seqDev_append (l l' : List Bool) : seqDev (l ++ l') = seqDev l + seqDev l' := by
  simp only [seqDev, stateDeviation, List.length_append, List.count_append, Nat.cast_add]
  ring

private lemma seqDev_false : seqDev [false] = 1 / 2 := by
  norm_num [seqDev, stateDeviation]

private lemma seqDev_true : seqDev [true] = -(1 / 2) := by
  norm_num [seqDev, stateDeviation]

private lemma hasDerivAt_lengthGrowth (mu lam τ : ℝ) :
    HasDerivAt (lengthGrowth mu lam) (-(mu - lam) * lengthGrowth mu lam τ) τ := by
  refine ((hasDerivAt_id τ).const_mul (-(mu - lam))).exp.congr_deriv ?_
  simp only [lengthGrowth, id]
  ring

private lemma hasDerivAt_channelDecay (nu mu τ : ℝ) :
    HasDerivAt (channelDecay nu mu) (-(2 * nu + mu) * channelDecay nu mu τ) τ := by
  refine ((hasDerivAt_id τ).const_mul (-(2 * nu + mu))).exp.congr_deriv ?_
  simp only [channelDecay, id]
  ring

private lemma lengthGrowth_zero (mu lam : ℝ) : lengthGrowth mu lam 0 = 1 := by simp [lengthGrowth]

private lemma channelDecay_zero (nu mu : ℝ) : channelDecay nu mu 0 = 1 := by simp [channelDecay]

/-- The number of descendants of one site has the moments of a linear birth–death process. -/
private lemma siteDescs_length_moments (hnu : 0 ≤ nu) (hmu : 0 ≤ mu) (hlam : 0 ≤ lam)
    (hne : mu ≠ lam) {t : ℝ} (ht : 0 ≤ t) (s : Bool) :
    ∫ u, ((siteDescs u b site nu mu lam t s 0 0).length : ℝ) ∂noiseLaw = lengthGrowth mu lam t ∧
    ∫ u, ((siteDescs u b site nu mu lam t s 0 0).length : ℝ) ^ 2 ∂noiseLaw =
      (mu + lam) / (mu - lam) * (lengthGrowth mu lam t - lengthGrowth mu lam t ^ 2) +
        lengthGrowth mu lam t ^ 2 := by
  have hne' : mu - lam ≠ 0 := sub_ne_zero.mpr hne
  refine (siteDescs_moments (L := fun l => (l.length : ℝ)) (w := fun τ _ => lengthGrowth mu lam τ)
    (p := fun τ _ => (mu + lam) / (mu - lam) * (lengthGrowth mu lam τ - lengthGrowth mu lam τ ^ 2) +
      lengthGrowth mu lam τ ^ 2)
    hnu hmu hlam (by simp) (fun l l' => by simp) (fun s => by simp [lengthGrowth_zero])
    (fun s => by simp [lengthGrowth_zero]) (fun s τ => ?_) (fun s τ => ?_) ht s).2
  · exact (hasDerivAt_lengthGrowth mu lam τ).congr_deriv (by ring)
  · have h := hasDerivAt_lengthGrowth mu lam τ
    refine (((h.sub (h.pow 2)).const_mul ((mu + lam) / (mu - lam))).add (h.pow 2)).congr_deriv ?_
    simp only [Nat.cast_ofNat]
    field_simp
    ring

/-- The descendants of one site have mean deviation `exp (-(2ν + μ) t)` times that of the site,
and mean squared deviation `exp (-(μ - λ) t) / 4`. -/
private lemma siteDescs_dev_moments (hnu : 0 ≤ nu) (hmu : 0 ≤ mu) (hlam : 0 ≤ lam) {t : ℝ}
    (ht : 0 ≤ t) (s : Bool) :
    MemLp (fun u => seqDev (siteDescs u b site nu mu lam t s 0 0)) 2 noiseLaw ∧
    ∫ u, seqDev (siteDescs u b site nu mu lam t s 0 0) ∂noiseLaw =
      channelDecay nu mu t * seqDev [s] ∧
    ∫ u, seqDev (siteDescs u b site nu mu lam t s 0 0) ^ 2 ∂noiseLaw =
      lengthGrowth mu lam t / 4 := by
  refine siteDescs_moments (L := seqDev) (w := fun τ s => channelDecay nu mu τ * seqDev [s])
    (p := fun τ _ => lengthGrowth mu lam τ / 4) hnu hmu hlam seqDev_nil seqDev_append
    (fun s => by simp [channelDecay_zero])
    (fun s => by cases s <;> norm_num [lengthGrowth_zero, seqDev_false, seqDev_true])
    (fun s τ => ?_) (fun s τ => ?_) ht s
  · refine ((hasDerivAt_channelDecay nu mu τ).mul_const (seqDev [s])).congr_deriv ?_
    cases s <;> simp only [Bool.not_false, Bool.not_true, seqDev_false, seqDev_true] <;> ring
  · refine ((hasDerivAt_lengthGrowth mu lam τ).div_const 4).congr_deriv ?_
    rw [seqDev_false, seqDev_true]
    ring

/-! ### One edge -/

private lemma seqDev_flatMap (g : ℕ → List Bool) :
    ∀ l : List ℕ, seqDev (l.flatMap g) = (l.map fun j => seqDev (g j)).sum
  | [] => seqDev_nil
  | j :: l => by rw [List.flatMap_cons, seqDev_append, seqDev_flatMap g l, List.map_cons,
      List.sum_cons]

private lemma seqDev_flatMap_range (g : ℕ → List Bool) (n : ℕ) :
    seqDev ((List.range n).flatMap g) = ∑ j ∈ Finset.range n, seqDev (g j) :=
  seqDev_flatMap g (List.range n)

private lemma seqDev_eq_sum (l : List Bool) :
    seqDev l = ∑ j ∈ Finset.range l.length, seqDev [l.getD j false] := by
  rw [← seqDev_flatMap_range, ← List.map_eq_flatMap]
  congr 1
  exact List.ext_getElem (by simp) fun j h₁ h₂ => by simp [h₁]

private lemma seqDev_evolveEdge (u : IndelNoise) (t : ℝ) (l : List Bool) :
    seqDev (evolveEdge u b nu mu lam t l) =
      ∑ j ∈ Finset.range l.length, seqDev (siteDescs u b j nu mu lam t (l.getD j false) 0 0) :=
  seqDev_flatMap_range _ _

/-- An edge reads only its own slice of the noise. -/
private lemma dependsOn_evolveEdge (t : ℝ) (l : List Bool) :
    DependsOn (fun u => evolveEdge u b nu mu lam t l) {i : Coord | i.1 = b} := by
  intro u v huv
  have h : ∀ j s, siteDescs u b j nu mu lam t s 0 0 = siteDescs v b j nu mu lam t s 0 0 :=
    fun j s => dependsOn_siteDescs t s fun i hi => huv i hi.1
  simp only [evolveEdge, h]

/-- **Single channel, in test-function form.** If neither the parental sequence `P` nor `H` reads
the slice of the edge, then against `H` the deviation of the child is `exp (-(2ν + μ) t)` times
that of the parent. -/
private lemma integral_evolveEdge_mul (hnu : 0 ≤ nu) (hmu : 0 ≤ mu) (hlam : 0 ≤ lam) {t : ℝ}
    (ht : 0 ≤ t) {P : IndelNoise → List Bool} {H : IndelNoise → ℝ}
    (hP : DependsOn P {i : Coord | i.1 = b}ᶜ) (hH : DependsOn H {i : Coord | i.1 = b}ᶜ)
    (hi : Integrable (fun u => seqDev (evolveEdge u b nu mu lam t (P u)) * H u) noiseLaw) :
    Integrable (fun u => seqDev (P u) * H u) noiseLaw ∧
    ∫ u, seqDev (evolveEdge u b nu mu lam t (P u)) * H u ∂noiseLaw =
      channelDecay nu mu t * ∫ u, seqDev (P u) * H u ∂noiseLaw := by
  set S : Set Coord := {i : Coord | i.1 = b}
  have hs : ∀ u v, seqDev (evolveEdge (splice S u v) b nu mu lam t (P (splice S u v))) *
      H (splice S u v) = seqDev (evolveEdge u b nu mu lam t (P v)) * H v := by
    intro u v
    have h₁ : P (splice S u v) = P v := hP fun i hi => splice_of_notMem u v hi
    have h₂ : H (splice S u v) = H v := hH fun i hi => splice_of_notMem u v hi
    have h₃ : evolveEdge (splice S u v) b nu mu lam t (P v) = evolveEdge u b nu mu lam t (P v) :=
      dependsOn_evolveEdge t (P v) fun i hi => splice_of_mem u v hi
    rw [h₁, h₂, h₃]
  -- the parental sequence is now fixed, and the deviations of its sites decay one by one
  have hin : ∀ v, ∫ u, seqDev (evolveEdge u b nu mu lam t (P v)) * H v ∂noiseLaw =
      channelDecay nu mu t * (seqDev (P v) * H v) := by
    intro v
    simp only [seqDev_evolveEdge]
    rw [integral_mul_const, integral_finsetSum _ fun j _ =>
      (siteDescs_dev_moments hnu hmu hlam ht ((P v).getD j false)).1.integrable one_le_two]
    simp only [(siteDescs_dev_moments hnu hmu hlam ht _).2.1]
    rw [← Finset.mul_sum, ← seqDev_eq_sum, mul_assoc]
  refine ⟨?_, ?_⟩
  · have h := ((measurePreserving_splice S).integrable_comp_of_integrable hi).integral_prod_right
    simp only [Function.comp_def, hs, hin] at h
    exact (integrable_const_mul_iff (Real.exp_pos _).ne'.isUnit _).mp h
  · rw [integral_splice_symm S hi]
    simp only [hs, hin]
    exact integral_const_mul _ _

/-! ### The root and the stem -/

/-- State of root site `j`. -/
private noncomputable def rootBit (j : ℕ) (u : IndelNoise) : Bool :=
  decide ((u (ForkBranch.root, j, 0, 0, 3) : ℝ) < 1 / 2)

/-- Deviation, at the end of the stem, of the descendants of root site `j`. -/
private noncomputable def stemTerm (nu mu lam t : ℝ) (j : ℕ) (u : IndelNoise) : ℝ :=
  seqDev (siteDescs u ForkBranch.stem j nu mu lam t (rootBit j u) 0 0)

private lemma stemDev_eq_sum (k : ℕ) (t : ℝ) (u : IndelNoise) :
    stemDev k nu mu lam t u = ∑ j ∈ Finset.range k, stemTerm nu mu lam t j u := by
  rw [stemDev, stemSeq, seqDev_evolveEdge, List.length_ofFn]
  refine Finset.sum_congr rfl fun j hj => ?_
  have h : (List.ofFn (rootSeq k u)).getD j false = rootBit j u := by
    simp [List.getD_eq_getElem?_getD, Finset.mem_range.mp hj, rootSeq, rootBit]
  rw [stemTerm, h]

/-- Distinct root sites and their descendants read disjoint parts of the noise. -/
private lemma dependsOn_stemTerm (t : ℝ) (j : ℕ) :
    DependsOn (stemTerm nu mu lam t j) {i : Coord | i.2.1 = j} := by
  intro u v huv
  have h₁ : rootBit j u = rootBit j v := by
    simp only [rootBit, huv (ForkBranch.root, j, 0, 0, 3) rfl]
  have h₂ : ∀ s, siteDescs u ForkBranch.stem j nu mu lam t s 0 0 =
      siteDescs v ForkBranch.stem j nu mu lam t s 0 0 :=
    fun s => dependsOn_siteDescs t s fun i hi => huv i hi.2
  simp only [stemTerm, h₁, h₂]

private lemma integral_rootBit (j : ℕ) (g : Bool → ℝ) :
    ∫ u, g (rootBit j u) ∂noiseLaw = (g false + g true) / 2 := by
  have h := measurePreserving_eval_infinitePi
    (fun _ : Coord => (volume : Measure I)) (ForkBranch.root, j, 0, 0, 3)
  rw [← integral_coin g, ← h.map_eq]
  exact (integral_map h.measurable.aemeasurable
    (measurable_coin (fun s _ => g s) (fun _ => measurable_const)
      measurable_id).aestronglyMeasurable).symm

/-- The contribution of one root site to the deviation at the end of the stem is centred, with mean
square `exp (-(μ - λ) t) / 4`. -/
private lemma stemTerm_moments (hnu : 0 ≤ nu) (hmu : 0 ≤ mu) (hlam : 0 ≤ lam) {t : ℝ}
    (ht : 0 ≤ t) (j : ℕ) :
    MemLp (stemTerm nu mu lam t j) 2 noiseLaw ∧
    ∫ u, stemTerm nu mu lam t j u ∂noiseLaw = 0 ∧
    ∫ u, stemTerm nu mu lam t j u ^ 2 ∂noiseLaw = lengthGrowth mu lam t / 4 := by
  have hm := fun s => siteDescs_dev_moments (b := ForkBranch.stem) (site := j) hnu hmu hlam ht s
  have hLp : MemLp (stemTerm nu mu lam t j) 2 noiseLaw := by
    classical
    have hs : MeasurableSet {u : IndelNoise | (u (ForkBranch.root, j, 0, 0, 3) : ℝ) < 1 / 2} :=
      measurableSet_lt (measurable_pi_apply _).subtype_coe measurable_const
    refine (MemLp.piecewise hs.nullMeasurableSet ((hm true).1.restrict _)
      ((hm false).1.restrict _)).ae_eq (ae_of_all _ fun u => ?_)
    by_cases hu : (u (ForkBranch.root, j, 0, 0, 3) : ℝ) < 1 / 2
    · simp only [stemTerm, rootBit, decide_eq_true hu]
      exact piecewise_eq_of_mem _ _ _ hu
    · simp only [stemTerm, rootBit, decide_eq_false hu]
      exact piecewise_eq_of_notMem _ _ _ hu
  -- integrate over the stem slice first, with the root fixed
  set S : Set Coord := {i : Coord | i.1 = ForkBranch.stem} with hS
  have hs : ∀ u v, stemTerm nu mu lam t j (splice S u v) =
      seqDev (siteDescs u ForkBranch.stem j nu mu lam t (rootBit j v) 0 0) := by
    intro u v
    have h₁ : rootBit j (splice S u v) = rootBit j v := by
      simp only [rootBit]
      rw [splice_of_notMem u v (by simp [hS])]
    have h₂ : ∀ s, siteDescs (splice S u v) ForkBranch.stem j nu mu lam t s 0 0 =
        siteDescs u ForkBranch.stem j nu mu lam t s 0 0 :=
      fun s => dependsOn_siteDescs t s fun i hi => splice_of_mem u v hi.1
    simp only [stemTerm, h₁, h₂]
  refine ⟨hLp, ?_, ?_⟩
  · rw [integral_splice_symm S (hLp.integrable one_le_two)]
    simp only [hs, (hm _).2.1]
    rw [integral_const_mul, integral_rootBit j fun s => seqDev [s], seqDev_false, seqDev_true]
    ring
  · rw [integral_splice_symm S hLp.integrable_sq]
    simp only [hs, (hm _).2.2]
    simp

/-- The mean squared deviation at the end of the stem is a quarter of the mean length there: the
descendants of distinct root sites are independent, with centred deviations. -/
private lemma integral_stemDev_sq (hnu : 0 ≤ nu) (hmu : 0 ≤ mu) (hlam : 0 ≤ lam) {t : ℝ}
    (ht : 0 ≤ t) (k : ℕ) :
    ∫ u, stemDev k nu mu lam t u * stemDev k nu mu lam t u ∂noiseLaw =
      k * lengthGrowth mu lam t / 4 := by
  have hm := fun j => stemTerm_moments hnu hmu hlam ht j
  have hij : ∀ i j, ∫ u, stemTerm nu mu lam t i u * stemTerm nu mu lam t j u ∂noiseLaw =
      if i = j then lengthGrowth mu lam t / 4 else 0 := by
    intro i j
    split_ifs with h
    · subst h
      simpa only [sq] using (hm i).2.2
    · rw [integral_mul_of_dependsOn (S := {c : Coord | c.2.1 = i}) (T := {c : Coord | c.2.1 = j})
        (Set.disjoint_left.mpr fun c hi hj => h (hi.symm.trans hj)) (dependsOn_stemTerm t i)
        (dependsOn_stemTerm t j) (hm i).1.aestronglyMeasurable (hm j).1.aestronglyMeasurable,
        (hm i).2.1, zero_mul]
  have hint : ∀ i j, Integrable (fun u => stemTerm nu mu lam t i u * stemTerm nu mu lam t j u)
      noiseLaw := fun i j => (hm i).1.integrable_mul (hm j).1
  simp only [stemDev_eq_sum, Finset.sum_mul_sum]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j]
  have hinner : ∀ i ∈ Finset.range k,
      ∫ u, ∑ j ∈ Finset.range k, stemTerm nu mu lam t i u * stemTerm nu mu lam t j u ∂noiseLaw =
        lengthGrowth mu lam t / 4 := by
    intro i hi
    rw [integral_finsetSum _ fun j _ => hint i j]
    simp only [hij]
    rw [Finset.sum_ite_eq, ite_eq_left hi]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

/-! ### The fork -/

private lemma seqDev_ofFn_rootSeq (k : ℕ) (u : IndelNoise) :
    seqDev (List.ofFn (rootSeq k u)) = rootDev k u := by
  simp [seqDev, rootDev, rootZeroCount]

private lemma dependsOn_rootSeq (k : ℕ) (hb : b ≠ ForkBranch.root) :
    DependsOn (rootSeq k) {i : Coord | i.1 = b}ᶜ := by
  intro u v huv
  funext i
  simp only [rootSeq, huv (ForkBranch.root, i.val, 0, 0, 3) hb.symm]

private lemma dependsOn_stemSeq (k : ℕ) (nu mu lam t : ℝ) (hr : b ≠ ForkBranch.root)
    (hs : b ≠ ForkBranch.stem) :
    DependsOn (fun u => stemSeq k u nu mu lam t) {i : Coord | i.1 = b}ᶜ := by
  intro u v huv
  simp only [stemSeq, dependsOn_rootSeq k hr huv]
  exact dependsOn_evolveEdge t _ fun i hi => huv i fun h => hs (h.symm.trans hi)

private lemma dependsOn_leafDevB (k : ℕ) (nuU muU lamU tu nu mu lam t : ℝ) :
    DependsOn (leafDevB k nuU muU lamU tu nu mu lam t) {i : Coord | i.1 = ForkBranch.leafA}ᶜ := by
  intro u v huv
  have h : stemSeq k u nuU muU lamU tu = stemSeq k v nuU muU lamU tu :=
    dependsOn_stemSeq k nuU muU lamU tu (by simp) (by simp) huv
  simp only [leafDevB, leafSeqB, h]
  exact congrArg seqDev (dependsOn_evolveEdge t _ fun i hi =>
    huv i fun h' => nomatch h'.symm.trans hi)

end Proof

-- `hLenMean` and `hForkScaled` are kept from the wanted statement, but the proof does not need
-- them: `siteDescs_moments` gives the first, and the second follows from `hFork`. Of the conditions
-- on the test functions `G`, the proof uses only integrability against the deviation of the child.
set_option linter.unusedVariables false in
/-- **Expected state-deviation correlation under an indel process.** On the fork
`r → u → (a, b)` of the two-state substitution–insertion–deletion process
(`siteDescs`, per present site, with uniform insertions and an i.i.d. uniform
root), the descendants of one ancestral site satisfy the linear birth–death
moments `E[K] = e^{-(μ-λ)t}` and
`Var[K] = (μ+λ)/(μ-λ) · (e^{-(μ-λ)t} - e^{-2(μ-λ)t})` for `μ ≠ λ`; each edge
satisfies the single-channel law `E[Δ_child | K, Z] = e^{-(2ν+μ)t} Δ_parent`
in test-function form; and the mean of the alignment-free statistic
`D(a,b) = Δ_a Δ_b` is
`e^{-(2ν_a+μ_a)t_a} e^{-(2ν_b+μ_b)t_b} e^{-(μ_u-λ_u)t_u} k/4`. Under a molecular
clock (shared rates, contemporaneous leaves) this is `e^{-(4ν+μ+λ)t} κ` with
`κ = k e^{-(μ-λ)(t_u+t)}/4`, and `-2 log E[κ⁻¹ D(a,b)] = 2βt` with
`β = 4ν+μ+λ`, an additive tree metric. Insertions are per site: each present site gives
birth to a site immediately to its right, and an empty sequence stays empty, as the source
describes after Definition 1.1 and in Remark 1.2. Edge lengths are positive and rates
nonnegative (Definition 1.1 states no range); the single-site moments use a separate edge
`(t₁; ν₁, μ₁, λ₁)` with `μ₁ ≠ λ₁`. Integrability records the finite-moment
hypotheses; the logarithmic identity assumes a nonempty root (`0 < k`).

Sources: Constantinos Daskalakis and Sebastien Roch, "Alignment-free
phylogenetic reconstruction: sample complexity via a branching process
analysis", arXiv:1109.5002 (2011), Section 1.1 (Definitions 1.1 and 1.3–1.5)
and Section 2.2 (Lemmas 2.2–2.4 and the moment formulas preceding them),
https://doi.org/10.48550/arXiv.1109.5002. Published version: The Annals of
Applied Probability 23(2) (2013), 693–721,
https://doi.org/10.1214/12-aap852; locators above refer to the arXiv version. -/
@[nolint unusedArguments]
theorem expected_deviationCorrelation
    (k : ℕ)
    (tu nuU muU lamU ta nuA muA lamA tb nuB muB lamB : ℝ)
    (t₁ nu₁ mu₁ lam₁ : ℝ)
    (htu : 0 < tu) (hta : 0 < ta) (htb : 0 < tb) (ht₁ : 0 < t₁)
    (hnuU : 0 ≤ nuU) (hmuU : 0 ≤ muU) (hlamU : 0 ≤ lamU)
    (hnuA : 0 ≤ nuA) (hmuA : 0 ≤ muA) (hlamA : 0 ≤ lamA)
    (hnuB : 0 ≤ nuB) (hmuB : 0 ≤ muB) (hlamB : 0 ≤ lamB)
    (hnu₁ : 0 ≤ nu₁) (hmu₁ : 0 ≤ mu₁) (hlam₁ : 0 ≤ lam₁)
    (hne : mu₁ ≠ lam₁)
    (hLenMean : Integrable
      (fun ω => (singleSiteCount ForkBranch.probe nu₁ mu₁ lam₁ t₁ false ω : ℝ))
      noiseLaw)
    (hLenSq : MemLp
      (fun ω => (singleSiteCount ForkBranch.probe nu₁ mu₁ lam₁ t₁ false ω : ℝ))
      2 noiseLaw)
    (hFork : Integrable
      (fun ω => leafDevA k nuU muU lamU tu nuA muA lamA ta ω *
        leafDevB k nuU muU lamU tu nuB muB lamB tb ω) noiseLaw)
    (hForkScaled : Integrable
      (fun ω => (clockScale k muA lamA tu ta)⁻¹ *
        (leafDevA k nuU muU lamU tu nuA muA lamA ta ω *
          leafDevB k nuU muU lamU tu nuB muB lamB tb ω)) noiseLaw) :
    (∫ ω, (singleSiteCount ForkBranch.probe nu₁ mu₁ lam₁ t₁ false ω : ℝ)
      ∂noiseLaw = lengthGrowth mu₁ lam₁ t₁) ∧
    (Var[(fun ω =>
        (singleSiteCount ForkBranch.probe nu₁ mu₁ lam₁ t₁ false ω : ℝ));
        noiseLaw]
      = (mu₁ + lam₁) / (mu₁ - lam₁) *
        (lengthGrowth mu₁ lam₁ t₁ - (lengthGrowth mu₁ lam₁ t₁) ^ 2)) ∧
    (∀ G : ℕ × ℕ → ℝ, Measurable G →
      (∃ C : ℝ, ∀ s, |G s| ≤ C * (1 + |stateDeviation s.1 s.2|)) →
      Integrable
        (fun ω => stemDev k nuU muU lamU tu ω * G (rootCounts k ω)) noiseLaw →
      Integrable
        (fun ω => rootDev k ω * G (rootCounts k ω)) noiseLaw →
      ∫ ω, stemDev k nuU muU lamU tu ω * G (rootCounts k ω) ∂noiseLaw =
        channelDecay nuU muU tu *
          ∫ ω, rootDev k ω * G (rootCounts k ω) ∂noiseLaw) ∧
    (∀ G : ℕ × ℕ → ℝ, Measurable G →
      (∃ C : ℝ, ∀ s, |G s| ≤ C * (1 + |stateDeviation s.1 s.2|)) →
      Integrable
        (fun ω => leafDevA k nuU muU lamU tu nuA muA lamA ta ω *
          G (stemCounts k nuU muU lamU tu ω)) noiseLaw →
      Integrable
        (fun ω => stemDev k nuU muU lamU tu ω *
          G (stemCounts k nuU muU lamU tu ω)) noiseLaw →
      ∫ ω, leafDevA k nuU muU lamU tu nuA muA lamA ta ω *
        G (stemCounts k nuU muU lamU tu ω) ∂noiseLaw =
        channelDecay nuA muA ta * ∫ ω, stemDev k nuU muU lamU tu ω *
          G (stemCounts k nuU muU lamU tu ω) ∂noiseLaw) ∧
    (∀ G : ℕ × ℕ → ℝ, Measurable G →
      (∃ C : ℝ, ∀ s, |G s| ≤ C * (1 + |stateDeviation s.1 s.2|)) →
      Integrable
        (fun ω => leafDevB k nuU muU lamU tu nuB muB lamB tb ω *
          G (stemCounts k nuU muU lamU tu ω)) noiseLaw →
      Integrable
        (fun ω => stemDev k nuU muU lamU tu ω *
          G (stemCounts k nuU muU lamU tu ω)) noiseLaw →
      ∫ ω, leafDevB k nuU muU lamU tu nuB muB lamB tb ω *
        G (stemCounts k nuU muU lamU tu ω) ∂noiseLaw =
        channelDecay nuB muB tb * ∫ ω, stemDev k nuU muU lamU tu ω *
          G (stemCounts k nuU muU lamU tu ω) ∂noiseLaw) ∧
    (∫ ω, corrStatistic
        (leafDevA k nuU muU lamU tu nuA muA lamA ta)
        (leafDevB k nuU muU lamU tu nuB muB lamB tb) ω ∂noiseLaw =
      channelDecay nuA muA ta * channelDecay nuB muB tb *
        lengthGrowth muU lamU tu * (k : ℝ) / 4) ∧
    ((nuA = nuB ∧ nuB = nuU ∧ muA = muB ∧ muB = muU ∧
      lamA = lamB ∧ lamB = lamU ∧ ta = tb) →
      ∫ ω, corrStatistic
        (leafDevA k nuU muU lamU tu nuA muA lamA ta)
        (leafDevB k nuU muU lamU tu nuB muB lamB tb) ω ∂noiseLaw =
        Real.exp (-clockRate nuA muA lamA * ta) *
          clockScale k muA lamA tu ta) ∧
    ((nuA = nuB ∧ nuB = nuU ∧ muA = muB ∧ muB = muU ∧
      lamA = lamB ∧ lamB = lamU ∧ ta = tb) →
      0 < k →
      -2 * Real.log (∫ ω, (clockScale k muA lamA tu ta)⁻¹ *
        (corrStatistic
          (leafDevA k nuU muU lamU tu nuA muA lamA ta)
          (leafDevB k nuU muU lamU tu nuB muB lamB tb) ω) ∂noiseLaw) =
        2 * clockRate nuA muA lamA * ta) := by
  have hLen := siteDescs_length_moments (b := ForkBranch.probe) (site := 0) hnu₁ hmu₁ hlam₁ hne
    ht₁.le false
  -- the correlation: average over the slice of leaf `a`, then over that of leaf `b`
  have hA := integral_evolveEdge_mul (b := ForkBranch.leafA) hnuA hmuA hlamA hta.le
    (dependsOn_stemSeq k nuU muU lamU tu (by simp) (by simp))
    (dependsOn_leafDevB k nuU muU lamU tu nuB muB lamB tb) hFork
  have hB := integral_evolveEdge_mul (b := ForkBranch.leafB)
    (P := fun ω => stemSeq k ω nuU muU lamU tu) (H := stemDev k nuU muU lamU tu)
    hnuB hmuB hlamB htb.le (dependsOn_stemSeq k nuU muU lamU tu (by simp) (by simp))
    (fun _ _ h => congrArg seqDev (dependsOn_stemSeq k nuU muU lamU tu (by simp) (by simp) h))
    (hA.1.congr (ae_of_all _ fun ω => mul_comm _ _))
  have hcorr : ∫ ω, corrStatistic (leafDevA k nuU muU lamU tu nuA muA lamA ta)
      (leafDevB k nuU muU lamU tu nuB muB lamB tb) ω ∂noiseLaw = channelDecay nuA muA ta *
        channelDecay nuB muB tb * lengthGrowth muU lamU tu * (k : ℝ) / 4 :=
    calc
      _ = channelDecay nuA muA ta * ∫ ω, stemDev k nuU muU lamU tu ω *
          leafDevB k nuU muU lamU tu nuB muB lamB tb ω ∂noiseLaw := hA.2
      _ = channelDecay nuA muA ta * ∫ ω, leafDevB k nuU muU lamU tu nuB muB lamB tb ω *
          stemDev k nuU muU lamU tu ω ∂noiseLaw := by simp only [mul_comm (stemDev _ _ _ _ _ _)]
      _ = channelDecay nuA muA ta * (channelDecay nuB muB tb *
          ∫ ω, stemDev k nuU muU lamU tu ω * stemDev k nuU muU lamU tu ω ∂noiseLaw) :=
        congrArg _ hB.2
      _ = _ := by rw [integral_stemDev_sq hnuU hmuU hlamU htu.le]; ring
  have hclock : (nuA = nuB ∧ nuB = nuU ∧ muA = muB ∧ muB = muU ∧ lamA = lamB ∧ lamB = lamU ∧
      ta = tb) → ∫ ω, corrStatistic (leafDevA k nuU muU lamU tu nuA muA lamA ta)
        (leafDevB k nuU muU lamU tu nuB muB lamB tb) ω ∂noiseLaw =
          Real.exp (-clockRate nuA muA lamA * ta) * clockScale k muA lamA tu ta := by
    rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have h : channelDecay nuA muA ta * channelDecay nuA muA ta * lengthGrowth muA lamA tu =
        Real.exp (-clockRate nuA muA lamA * ta) * Real.exp (-(muA - lamA) * (tu + ta)) := by
      simp only [channelDecay, lengthGrowth, clockRate, ← Real.exp_add]
      congr 1
      ring
    rw [hcorr, h, clockScale]
    ring
  refine ⟨hLen.1, ?_, fun G _ _ hG _ => ?_, fun G _ _ hG _ => ?_, fun G _ _ hG _ => ?_, hcorr,
    hclock, fun h hk => ?_⟩
  · rw [variance_eq_sub hLenSq]
    exact (congrArg₂ (fun x y : ℝ => x - y ^ 2) hLen.2 hLen.1).trans (by ring)
  · have h := (integral_evolveEdge_mul (b := ForkBranch.stem)
      (P := fun ω => List.ofFn (rootSeq k ω)) (H := fun ω => G (rootCounts k ω))
      hnuU hmuU hlamU htu.le
      (fun _ _ h => congrArg List.ofFn (dependsOn_rootSeq k (by simp) h))
      (fun _ _ h => congrArg (fun s => G (k, rootZeroCount k s)) (dependsOn_rootSeq k (by simp) h))
      hG).2
    simp only [seqDev_ofFn_rootSeq] at h
    exact h
  · exact (integral_evolveEdge_mul (b := ForkBranch.leafA) hnuA hmuA hlamA hta.le
      (dependsOn_stemSeq k nuU muU lamU tu (by simp) (by simp))
      (fun _ _ h => congrArg (fun s : List Bool => G (s.length, List.count false s))
        (dependsOn_stemSeq k nuU muU lamU tu (by simp) (by simp) h)) hG).2
  · exact (integral_evolveEdge_mul (b := ForkBranch.leafB) hnuB hmuB hlamB htb.le
      (dependsOn_stemSeq k nuU muU lamU tu (by simp) (by simp))
      (fun _ _ h => congrArg (fun s : List Bool => G (s.length, List.count false s))
        (dependsOn_stemSeq k nuU muU lamU tu (by simp) (by simp) h)) hG).2
  · have hκ : clockScale k muA lamA tu ta ≠ 0 := by
      have : (0 : ℝ) < k := by exact_mod_cast hk
      unfold clockScale
      positivity
    rw [integral_const_mul, hclock h, mul_left_comm, inv_mul_cancel₀ hκ, mul_one, Real.log_exp]
    ring

end WantedExt.Biology.IndelStateDeviationCorrelationWanted

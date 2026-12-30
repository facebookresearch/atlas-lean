/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.Topology.Order.IsLUB
import Mathlib.Topology.Order.Monotone

/-!
# Finite-horizon quantiles under pruning

An original history determines the potential birth times at the addresses of a branching
process. The latest child index is first, so the ancestors are suffixes. Coupling all schedules
by the same uniform marks lets us compare quantiles at a prescribed probability, even at a jump.
-/

@[expose] public section

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal unitInterval

namespace Pruned
namespace Horizon

/-- Independent uniform marks indexed by all potential addresses. The original history
has a separate probability law, independent of this product. -/
noncomputable abbrev marks := Measure.infinitePi (fun _ : List ℕ => (volume : Measure I))

/-- Keep the root `[]` and all individuals whose nonroot ancestors and own address have
birth times at most `t` and belong to the set `s` of successful birth decisions.
Time `∞` represents an absent birth. The root starts at zero and needs no decision. -/
def through (b : List ℕ → ℝ≥0∞) (t : ℝ≥0) (s : Set (List ℕ)) : Set (List ℕ) :=
  {a | ∀ d : List ℕ, d <:+ a → d ≠ [] → b d ≤ t ∧ d ∈ s}

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Evaluate `f` on the original history and the retained addresses through `t`. The history
supplies the lifetimes, so this includes any function of the retained population path up to `t`.
At a potential birth of time `s` the decision succeeds if its mark exceeds `α s`. -/
noncomputable def observation (b : Ω → List ℕ → ℝ≥0∞) (t : ℝ≥0)
    (f : Ω → Set (List ℕ) → ℝ≥0∞) (α : ℝ≥0 → I) (w : Ω × (List ℕ → I)) : ℝ≥0∞ :=
  f w.1 (through (b w.1) t {d | α (b w.1 d).toNNReal < w.2 d})

/-- Mass of the observations at most `x` under the product of `μ` and the mark law.
For a probability `μ` and an a.e. measurable observation this is its distribution function. -/
noncomputable def distribution (μ : Measure Ω) (b : Ω → List ℕ → ℝ≥0∞) (t : ℝ≥0)
    (f : Ω → Set (List ℕ) → ℝ≥0∞) (α : ℝ≥0 → I) (x : ℝ≥0∞) : ℝ≥0∞ :=
  (μ.prod marks) {w | observation b t f α w ≤ x}

/-- The lower quantile at probability `p`. This equals `∞` when no finite threshold
has probability at least `p`. -/
noncomputable def quantile (F : ℝ≥0∞ → ℝ≥0∞) (p : ℝ≥0∞) : ℝ≥0∞ :=
  sInf {x | p ≤ F x}

variable {b : Ω → List ℕ → ℝ≥0∞} {t : ℝ≥0} {f : Ω → Set (List ℕ) → ℝ≥0∞}
  {a : ℕ → ℝ≥0 → I} {α : ℝ≥0 → I}

-- With the history fixed, each mark avoids its threshold. Only finitely many comparisons
-- can affect the observation, regardless of the expected number of births.
omit [MeasurableSpace Ω] in
private lemma stabilize (ha : TendstoUniformly a α atTop) (ω : Ω)
    (hfin : {d | b ω d ≤ (t : ℝ≥0∞)}.Finite) :
    ∀ᵐ u ∂marks, ∀ᶠ n in atTop, observation b t f (a n) (ω, u) = observation b t f α (ω, u) := by
  have avoid : ∀ᵐ u ∂marks, ∀ d, u d ≠ α (b ω d).toNNReal := by
    refine ae_all_iff.mpr fun d => ?_
    rw [ae_iff]
    simp only [not_not]
    let r := α (b ω d).toNNReal
    change marks (Function.eval d ⁻¹' {r}) = 0
    have he := measurePreserving_eval_infinitePi (fun _ : List ℕ => (volume : Measure I)) d
    rw [he.measure_preimage (measurableSet_singleton r).nullMeasurableSet, measure_singleton]
  filter_upwards [avoid] with u hu
  have h : ∀ᶠ n in atTop, ∀ d ∈ {d | b ω d ≤ (t : ℝ≥0∞)},
      a n (b ω d).toNNReal < u d ↔ α (b ω d).toNNReal < u d := by
    refine (eventually_all_finite hfin).mpr fun d _ => ?_
    have hd := ha.tendsto_at (b ω d).toNNReal
    rcases (hu d).lt_or_gt with hlt | hgt
    · filter_upwards [hd.eventually_const_lt hlt] with n hn using iff_of_false hn.not_gt hlt.not_gt
    · filter_upwards [hd.eventually_lt_const hgt] with n hn using iff_of_true hn hgt
  filter_upwards [h] with n hn
  apply congrArg (f ω)
  ext x
  simp only [through, mem_ofPred_eq]
  exact forall_congr' fun d => imp_congr_right fun _ => imp_congr_right fun _ =>
    and_congr_right fun hd => hn d hd

variable {μ : Measure Ω} [IsProbabilityMeasure μ]

private lemma distribution_tendsto (hfin : ∀ᵐ ω ∂μ, {d | b ω d ≤ (t : ℝ≥0∞)}.Finite)
    (ha : TendstoUniformly a α atTop)
    (hm : ∀ n, AEMeasurable (observation b t f (a n)) (μ.prod marks))
    (hm₀ : AEMeasurable (observation b t f α) (μ.prod marks)) (x : ℝ≥0∞) :
    Tendsto (fun n => distribution μ b t f (a n) x) atTop (𝓝 (distribution μ b t f α x)) := by
  let Y n := (hm n).mk (observation b t f (a n))
  let Z := hm₀.mk (observation b t f α)
  have heq : ∀ᵐ w ∂μ.prod marks, ∀ᶠ n in atTop, Y n w = Z w := by
    refine (Measure.ae_prod_iff_ae_ae ?_).mpr ?_
    · simp only [eventually_atTop, ofPred_exists, ofPred_forall]
      exact MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun n =>
        MeasurableSet.iInter fun _ => measurableSet_eq_fun (hm n).measurable_mk hm₀.measurable_mk
    · have hmk := ae_all_iff.mpr fun n => (hm n).ae_eq_mk
      filter_upwards [hfin, Measure.ae_ae_of_ae_prod hmk, Measure.ae_ae_of_ae_prod hm₀.ae_eq_mk]
        with ω hω hy hz
      filter_upwards [hy, hz, stabilize (f := f) ha ω hω] with u hu hv he
      exact he.mono fun n hn => (hu n).symm.trans (hn.trans hv)
  have hlim : Tendsto (fun n => (μ.prod marks) {w | Y n w ≤ x}) atTop
      (𝓝 ((μ.prod marks) {w | Z w ≤ x})) := by
    refine tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure _
      (measurableSet_le hm₀.measurable_mk measurable_const)
      (fun n => measurableSet_le (hm n).measurable_mk measurable_const) ?_
    filter_upwards [heq] with w hw
    filter_upwards [hw] with n hn
    simp only [hn]
  have hrep (β : ℝ≥0 → I) (hβ : AEMeasurable (observation b t f β) (μ.prod marks)) :
      distribution μ b t f β x = (μ.prod marks) {w | hβ.mk (observation b t f β) w ≤ x} := by
    apply measure_congr
    filter_upwards [hβ.ae_eq_mk] with w hw
    simp only [hw]
  simp_rw [hrep _ hm₀, fun n => hrep _ (hm n)]
  exact hlim

private lemma through_mono (b : List ℕ → ℝ≥0∞) (t : ℝ≥0) : Monotone (through b t) := by
  intro s s' hs a ha d hd hn
  exact ⟨(ha d hd hn).1, hs (ha d hd hn).2⟩

omit [IsProbabilityMeasure μ] in
private lemma distribution_le (hf : ∀ ω, Monotone fun s => f ω (through (b ω) t s))
    {β : ℝ≥0 → I} (h : α ≤ β) (x : ℝ≥0∞) :
    distribution μ b t f α x ≤ distribution μ b t f β x := by
  apply measure_mono
  intro w hw
  exact le_trans (hf w.1 (fun _ hd => lt_of_le_of_lt (h _) hd)) hw

-- The lower test uses only monotonicity. For the upper test, pointwise domination of the
-- limit distribution suffices even if the quantile sits at an atom or before a plateau.
private lemma quantile_tendsto {F : ℝ≥0∞ → ℝ≥0∞} {G : ℕ → ℝ≥0∞ → ℝ≥0∞}
    (hm : ∀ n, Monotone (G n)) (ht : ∀ x, Tendsto (fun n => G n x) atTop (𝓝 (F x)))
    {p : ℝ≥0∞} (hp : p ≤ F ∞) (hq : quantile F p < ∞)
    (hu : (∀ n x, F x ≤ G n x) ∨ (ContinuousAt F (quantile F p) ∧
      ∀ x, quantile F p < x → x < ∞ → F (quantile F p) < F x)) :
    Tendsto (fun n => quantile (G n) p) atTop (𝓝 (quantile F p)) := by
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro l hl
    obtain ⟨x, hlx, hx⟩ := exists_between hl
    have hxp : F x < p := lt_of_not_ge fun h => hx.not_ge (sInf_le h)
    filter_upwards [(ht x).eventually_lt_const hxp] with n hn
    exact hlx.trans_le (le_sInf fun y hy => le_of_not_gt fun h =>
      hn.not_ge (le_trans hy (hm n h.le)))
  · intro r hr
    rcases hu with h | ⟨hc, hs⟩
    · exact Eventually.of_forall fun n => lt_of_le_of_lt
        (sInf_le_sInf fun x hx => le_trans hx (h n x)) hr
    have hmem : p ≤ F (quantile F p) := by
      by_contra! hlt
      have hcl := sInf_mem_closure (s := {x | p ≤ F x}) ⟨∞, hp⟩
      obtain ⟨x, hx, hxp⟩ := ((mem_closure_iff_frequently.mp hcl).and_eventually
        (hc.eventually (Iio_mem_nhds hlt))).exists
      exact (not_lt_of_ge hx) hxp
    obtain ⟨x, hx, hxr⟩ := exists_between (lt_min hr hq)
    have hxp := hmem.trans_lt (hs x hx (lt_min_iff.mp hxr).2)
    filter_upwards [(ht x).eventually_const_lt hxp] with n hn
    exact lt_of_le_of_lt (sInf_le hn.le) (lt_min_iff.mp hxr).1

/-- Birth times for a deterministic single line of descent, as when each individual lives
two time units and makes one contact at age one. Its child has index zero, so generation `n`
is born at time `n`. -/
noncomputable def lineBirth (_ : Unit) (d : List ℕ) : ℝ≥0∞ :=
  if d = List.replicate d.length 0 then d.length else ∞

/-- The indicator that at least two individuals have been retained. On the single line of
descent through time one this is the indicator that the population at time one is two:
the root is still alive, and the only possible additional individual is its child. -/
noncomputable def childIndicator (_ : Unit) (s : Set (List ℕ)) : ℝ≥0∞ := by
  classical
  exact if s.Nontrivial then 1 else 0

private lemma line_finite (s : ℝ≥0) : {d | lineBirth () d ≤ (s : ℝ≥0∞)}.Finite := by
  refine ((finite_Iic ⌈s⌉₊).image fun n => List.replicate n (0 : ℕ)).subset ?_
  intro d hd
  change lineBirth () d ≤ (s : ℝ≥0∞) at hd
  unfold lineBirth at hd
  split at hd
  next he =>
    refine ⟨d.length, ?_, he.symm⟩
    rw [← ENNReal.coe_natCast, ENNReal.coe_le_coe] at hd
    exact Nat.cast_le (α := ℝ≥0) |>.mp (hd.trans (Nat.le_ceil s))
  next => exact (not_le_of_gt ENNReal.coe_lt_top hd).elim

private lemma child_decision (α : ℝ≥0 → I) (w : Unit × (List ℕ → I)) :
    observation lineBirth 1 childIndicator α w = if α 1 < w.2 [0] then 1 else 0 := by
  have h : [0] ∈ through (lineBirth w.1) 1 {d | α (lineBirth w.1 d).toNNReal < w.2 d} ↔
      α 1 < w.2 [0] := by
    constructor
    · intro hs
      simpa [lineBirth] using (hs [0] (List.suffix_refl _) (by simp)).2
    · intro hmark d hd hn
      rcases List.suffix_cons_iff.mp hd with rfl | hd
      · simpa [lineBirth] using hmark
      · exact (hn (List.suffix_nil.mp hd)).elim
  let s := through (lineBirth w.1) 1 {d | α (lineBirth w.1 d).toNNReal < w.2 d}
  have hroot : [] ∈ s := by simp [s, through]
  have hs : s.Nontrivial ↔ α 1 < w.2 [0] := by
    rw [Set.nontrivial_iff_exists_ne hroot, ← h]
    refine ⟨?_, fun hc => ⟨[0], hc, by simp⟩⟩
    rintro ⟨d, hd, hn⟩
    have hd' := (hd d (List.suffix_refl _) hn).1
    have he : d = [0] := by
      unfold lineBirth at hd'
      split at hd'
      next hd0 =>
        have hl : d.length ≤ 1 := by simpa using hd'
        have hlen : d.length = 1 := le_antisymm hl (List.length_pos_iff.mpr hn)
        rw [hlen] at hd0
        exact hd0
      next => simp at hd'
    exact he ▸ hd
  change childIndicator _ s = _
  simp [childIndicator, hs]

private lemma child_distribution (α : ℝ≥0 → I) {x : ℝ≥0∞} (hx : x < 1) :
    distribution (Measure.dirac ()) lineBirth 1 childIndicator α x = ENNReal.ofReal (α 1).val := by
  let e := fun w : Unit × (List ℕ → I) => w.2 [0]
  have he : MeasurePreserving e ((Measure.dirac ()).prod marks) volume :=
    (measurePreserving_eval_infinitePi (fun _ : List ℕ => (volume : Measure I)) [0]).comp
      measurePreserving_snd
  have h : {w | observation lineBirth 1 childIndicator α w ≤ x} = e ⁻¹' Iic (α 1) := by
    ext w
    simp only [mem_ofPred_eq, child_decision, mem_preimage, mem_Iic, e]
    split
    · next h => exact iff_of_false hx.not_ge h.not_ge
    · next h => exact iff_of_true bot_le (le_of_not_gt h)
  rw [distribution, h, he.measure_preimage measurableSet_Iic.nullMeasurableSet,
    unitInterval.volume_Iic]

private lemma line_medians :
    let F := distribution (Measure.dirac ()) lineBirth 1 childIndicator
    ∃ (c : ℕ → I) (r : I), StrictMono c ∧ (∀ n, c n < r) ∧
      TendstoUniformly (fun n (_ : ℝ≥0) => c n) (fun _ => r) atTop ∧
      quantile (F (fun _ => r)) (1 / 2) = 0 ∧ ∀ n, quantile (F (fun _ => c n)) (1 / 2) = 1 := by
  intro F
  let r : I := ⟨1 / 2, by constructor <;> norm_num⟩
  have hr : (0 : I) < r := by change (0 : ℝ) < 1 / 2; norm_num
  obtain ⟨c, hc, hc', ht⟩ := exists_seq_strictMono_tendsto' hr
  have he : ENNReal.ofReal r.val = 1 / 2 := by
    change ENNReal.ofReal (1 / 2) = 1 / 2
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  refine ⟨c, r, hc, fun n => (hc' n).2, Metric.tendstoUniformly_iff.mpr ?_, ?_, ?_⟩
  · intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp ht ε hε] with n hn s
    rwa [dist_comm]
  · apply bot_unique
    apply sInf_le
    exact ((child_distribution (fun _ => r) zero_lt_one).trans he).symm.le
  · intro n
    refine le_antisymm (sInf_le ?_) (le_sInf ?_)
    · have h1 : F (fun _ => c n) 1 = 1 := by
        have h : {w | observation lineBirth 1 childIndicator (fun _ => c n) w ≤ 1} = univ := by
          ext w
          simp only [mem_ofPred_eq, child_decision, mem_univ, iff_true]
          split <;> simp
        rw [show F = distribution (Measure.dirac ()) lineBirth 1 childIndicator from rfl,
          distribution, h, measure_univ]
      change (1 / 2 : ℝ≥0∞) ≤ F (fun _ => c n) 1
      rw [h1, ← he]
      simpa using ENNReal.ofReal_le_ofReal r.property.2
    · intro x hx
      apply le_of_not_gt
      intro hlt
      have hsmall : F (fun _ => c n) x < 1 / 2 := by
        rw [← he, show F = distribution (Measure.dirac ()) lineBirth 1 childIndicator from rfl,
          child_distribution _ hlt]
        exact (ENNReal.ofReal_lt_ofReal_iff (by change (0 : ℝ) < 1 / 2; norm_num)).mpr (hc' n).2
      exact hsmall.not_ge hx

end Horizon

open Horizon

/-- **Quantile convergence for pruned Crump–Mode–Jagers processes.** Fix a positive time `t`.
Use any probability law for original histories `ω` with almost surely finitely many potential
births by `t`, in particular a non-explosive process with one initial individual and i.i.d.
life histories. Use independent uniform marks to delete births and their descendants.
A function `f` of the original history and retained addresses through `t` takes values in
`[0,∞]` and is monotone under pruning. This includes every such functional of the population
path up to `t`. Only the observations for the schedules in question need be a.e. measurable.

Let the schedules converge uniformly on the nonnegative half-line. At any fixed level
`0 < p < 1` with finite limit quantile `q`, the quantiles converge to `q` if all approximating
schedules are pointwise at least the limit, or if the limit distribution is continuous and
strictly increasing at `q`. The first alternative allows atoms. In the second, only strict
increase to the right is needed. The same comparison works at horizon zero.

In contrast, on a deterministic single line of descent the first-child indicator at time one
has median one along constant schedules increasing uniformly from below, but median zero at
the limit. The original tree is locally finite, and the indicator is monotone and measurable.

Source: Frank Ball, Miguel González, Rodrigo Martínez, Maroussia Slavtchova-Bojkova,
*Stochastic monotonicity and continuity properties of functions defined on Crump-Mode-Jagers
branching processes, with application to vaccination in epidemic modelling*, Bernoulli 20(4)
(2014), 2076–2101, https://doi.org/10.3150/13-bej551, arXiv version (2014),
https://doi.org/10.48550/arXiv.1410.6020 (Section 2, Section 3.1, Theorem 3.4(b))
(not read; unverified). -/
theorem quantileConvergence :
    (∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (b : Ω → List ℕ → ℝ≥0∞) (t : ℝ≥0) (f : Ω → Set (List ℕ) → ℝ≥0∞),
      (∀ᵐ ω ∂μ, {d | b ω d ≤ (t : ℝ≥0∞)}.Finite) →
      (∀ ω, Monotone fun s => f ω (through (b ω) t s)) →
      ∀ (a : ℕ → ℝ≥0 → I) (α : ℝ≥0 → I), TendstoUniformly a α atTop →
        (∀ n, AEMeasurable (observation b t f (a n)) (μ.prod marks)) →
        AEMeasurable (observation b t f α) (μ.prod marks) →
        ∀ p ∈ Ioo (0 : ℝ≥0∞) 1,
          let F := distribution μ b t f α
          let q := quantile F p
          q < ∞ → ((∀ n, α ≤ a n) ∨ (ContinuousAt F q ∧ ∀ x, q < x → x < ∞ → F q < F x)) →
          Tendsto (fun n => quantile (distribution μ b t f (a n)) p) atTop (𝓝 q)) ∧
    (∀ s : ℝ≥0, {d | lineBirth () d ≤ (s : ℝ≥0∞)}.Finite) ∧
    (∀ ω, Monotone fun s => childIndicator ω (through (lineBirth ω) 1 s)) ∧
    (∀ s, childIndicator () s = 0 ∨ childIndicator () s = 1) ∧
    (∀ α, Measurable (observation lineBirth 1 childIndicator α)) ∧
    let F := distribution (Measure.dirac ()) lineBirth 1 childIndicator
    ∃ (c : ℕ → I) (r : I), StrictMono c ∧ (∀ n, c n < r) ∧
      TendstoUniformly (fun n (_ : ℝ≥0) => c n) (fun _ => r) atTop ∧
      quantile (F (fun _ => r)) (1 / 2) = 0 ∧ ∀ n, quantile (F (fun _ => c n)) (1 / 2) = 1 := by
  refine ⟨?_, line_finite, ?_, ?_, ?_, line_medians⟩
  · intro Ω _ μ _ b t f hfin hf a α ha hm hm₀ p hp F q hq hcase
    have htop : F ∞ = 1 := by simp [F, distribution]
    refine quantile_tendsto (fun n x y hxy => measure_mono fun _ hx => le_trans hx hxy)
      (distribution_tendsto hfin ha hm hm₀) (hp.2.le.trans htop.ge) hq ?_
    exact hcase.imp_left fun h n => distribution_le hf (h n)
  · intro ω s s' h
    by_cases hs : (through (lineBirth ω) 1 s).Nontrivial
    · simp [childIndicator, hs, hs.mono (through_mono _ _ h)]
    · simp [childIndicator, hs]
  · intro s
    by_cases h : s.Nontrivial <;> simp [childIndicator, h]
  · intro α
    simp_rw [funext (child_decision α)]
    exact Measurable.ite (measurableSet_lt measurable_const
      ((measurable_pi_apply _).comp measurable_snd)) measurable_const measurable_const

end Pruned

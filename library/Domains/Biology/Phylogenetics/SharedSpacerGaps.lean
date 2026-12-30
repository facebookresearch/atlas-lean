/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Data.Nat.Nth
public import Mathlib.Order.Interval.Finset.Nat

import Domains.Biology.PopulationGenetics.Haldane
import Mathlib.MeasureTheory.MeasurableSpace.NCard
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathlibExt.Analysis.SpecificLimits.PowerSeriesCoeffEqOfAgreeOnReciprocals
import MathlibExt.Probability.Distributions.CompetingExponentialClocks
import MathlibExt.Probability.Independence.SequenceConsequences
import MathlibExt.Probability.ProbabilityGeneratingFunction
import MathlibExt.Probability.Process.PoissonProcess
import MathlibExt.Probability.Renewal.Process

/-!
# Shared-spacer gaps in two CRISPR arrays

Construct the ordered independent loss process from exponential insertion waiting times,
independent spacer lifetimes, and uniform labels, and determine the joint law of the positions of
the spacers shared by the arrays at the ends of the two branches.

## Main definitions

* `noiseLaw θ ρ`: the joint law of the labels, the waiting times and the lifetimes.
* `array ω ℓ t`: the array on branch `ℓ` at time `t`.
* `sharedPosition s t i`: the one-based position in `s` of the `i`-th spacer that `s` shares
  with `t`.
* `ancestralGap ω T i`: the numbers of ancestral spacers that survive on one branch only, before
  the ancestral spacer number `i` that survives on both and after the previous one.
* `ancestralGapLaw p`: the law of these pairs of numbers.

## Main result

* `shared_spacer_gap_laws`: the independence and the laws of the gaps between shared spacers.
-/

@[expose] public section

namespace WantedExt.Biology.SharedSpacerGapsWanted

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal unitInterval

/-- Primitive noise: uniform label streams, insertion waiting times, and spacer lifetimes.
Label stream `0` is the ancestral array; streams `1,2` supply insertions. Loss clocks
are indexed by branch, origin (`0` ancestral, `1` inserted), and spacer index. -/
abbrev Noise := ((Fin 3 × ℕ) → unitInterval) ×
  ((Fin 2 × ℕ) → ℝ) × ((Fin 2 × Fin 2 × ℕ) → ℝ)

/-- Independent uniform labels, rate-`θ` exponential insertion waiting times, and
rate-`ρ` exponential loss clocks. The ancestral label stream has equilibrium law `π`;
sampling it at the common ancestor uses the source's equilibrium Lemma 2.2.
No endpoint survival probabilities or surviving-insertion counts enter this measure.
Outside positive rates the infinite-product construction may give the zero measure. -/
noncomputable def noiseLaw (θ ρ : ℝ) : Measure Noise :=
  (Measure.infinitePi (fun _ : Fin 3 × ℕ => (volume : Measure unitInterval))).prod
    ((Measure.infinitePi (fun _ : Fin 2 × ℕ => expMeasure θ)).prod
      (Measure.infinitePi (fun _ : Fin 2 × Fin 2 × ℕ => expMeasure ρ)))

/-- Time of insertion `n` on branch `ℓ`, with insertion indices starting at zero.
Sums of independent exponential waiting times realize the rate-`θ` insertion process. -/
noncomputable def insertionTime (ω : Noise) (ℓ : Fin 2) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), ω.2.1 (ℓ, k)

/-- Number of insertions by time `t`: the first insertion index whose time exceeds `t`.
If no such index exists the value is `0`; the theorem asserts nonexplosion almost surely. -/
noncomputable def birthCount (ω : Noise) (ℓ : Fin 2) (t : ℝ) : ℕ := by
  classical
  exact if h : ∃ n, t < insertionTime ω ℓ n then Nat.find h else 0

/-- Insertion indices alive at time `t`. An insertion at time `u` is kept exactly when
its independent loss clock exceeds `t - u`. -/
noncomputable def survivingInsertions (ω : Noise) (ℓ : Fin 2) (t : ℝ) : Finset ℕ := by
  classical
  exact (Finset.range (birthCount ω ℓ t)).filter
    (fun n => t - insertionTime ω ℓ n < ω.2.2 (ℓ, 1, n))

/-- An ancestral spacer is present at time `t` exactly when its loss clock exceeds `t`. -/
def survivesAncestor (ω : Noise) (ℓ : Fin 2) (t : ℝ) (k : ℕ) : Prop :=
  t < ω.2.2 (ℓ, 0, k)

/-- Array on branch `ℓ` at time `t`, indexed from zero at the leader.
Surviving insertions are read in decreasing insertion index (newest first), followed by
surviving ancestral spacers in their original order. Missing `Nat.nth` entries default
to zero; almost-sure infinitude in the theorem excludes missing ancestral entries. -/
noncomputable def array (ω : Noise) (ℓ : Fin 2) (t : ℝ) (n : ℕ) : unitInterval :=
  let J := survivingInsertions ω ℓ t
  if n < J.card then
    ω.1 (⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩, Nat.nth (fun k => k ∈ J) (J.card - 1 - n))
  else
    ω.1 (0, Nat.nth (survivesAncestor ω ℓ t) (n - J.card))

/-- One-based position of the `i`-th shared spacer of `s` in `t`, with position zero
for `i = 0`. Equality of labels defines sharing. `Nat.nth`'s fallback only affects
outcomes without enough shared spacers. -/
noncomputable def sharedPosition (s t : ℕ → unitInterval) : ℕ → ℕ
  | 0 => 0
  | i + 1 => Nat.nth (fun n => s n ∈ Set.range t) i + 1

/-- The zero-based ancestral index of the `i`-th spacer surviving in both branches.
The first shared ancestral spacer has index `i = 0`. -/
noncomputable def sharedAncestor (ω : Noise) (T : ℝ) (i : ℕ) : ℕ :=
  Nat.nth (fun k => survivesAncestor ω 0 T k ∧ survivesAncestor ω 1 T k) i

/-- Counts `(Aᵢ₊₁,Bᵢ₊₁)` of spacers surviving in only one branch before shared
ancestor `i`, after shared ancestor `i - 1` when `i > 0`. Spacers lost in both branches
and the shared endpoints are excluded. -/
noncomputable def ancestralGap (ω : Noise) (T : ℝ) (i : ℕ) : ℕ × ℕ := by
  classical
  let start := if i = 0 then 0 else sharedAncestor ω T (i - 1) + 1
  let interval := Finset.Ico start (sharedAncestor ω T i)
  exact
    (∑ k ∈ interval, if survivesAncestor ω 0 T k ∧ ¬survivesAncestor ω 1 T k then 1 else 0,
    ∑ k ∈ interval, if survivesAncestor ω 1 T k ∧ ¬survivesAncestor ω 0 T k then 1 else 0)

/-- The joint zero-based ancestral-gap measure, with mass
`choose (a + b) a * p / (2 - p) * ((1 - p) / (2 - p)) ^ (a + b)` at `(a,b)`. -/
noncomputable def ancestralGapLaw (p : unitInterval) : Measure (ℕ × ℕ) :=
  Measure.sum (fun x : ℕ × ℕ =>
    ENNReal.ofReal (((x.1 + x.2).choose x.1 : ℝ) * (p : ℝ) / (2 - (p : ℝ)) *
      ((1 - (p : ℝ)) / (2 - (p : ℝ))) ^ (x.1 + x.2)) • Measure.dirac x)

/-! ### Arrivals still alive at a given time -/

section Arrivals

/-- The law of a sequence of independent exponential variables of rate `r`. -/
private noncomputable def expSeq (r : ℝ) : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun _ : ℕ => expMeasure r

/-- The `k`-th waiting time, as a random variable on the space of sequences. -/
private def wait (k : ℕ) (x : ℕ → ℝ) : ℝ := x k

/-- The number of arrivals in `[0, t]`, with waiting times `z.1` and lifetimes `z.2`, that are
still alive at time `t`. -/
private noncomputable def kept (t : ℝ≥0) (z : (ℕ → ℝ) × (ℕ → ℝ)) : ℕ :=
  ∑ n ∈ Finset.range (PoissonProcess.count wait t z.1),
    if (t : ℝ) - PoissonProcess.arrivalTime wait (n + 1) z.1 < z.2 n then 1 else 0

private lemma isProbabilityMeasure_expSeq {r : ℝ} (hr : 0 < r) : IsProbabilityMeasure (expSeq r) :=
  have := isProbabilityMeasure_expMeasure hr
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi fun _ : ℕ => expMeasure r))

private lemma hasLaw_wait {r : ℝ} (hr : 0 < r) (k : ℕ) :
    HasLaw (wait k) (expMeasure r) (expSeq r) :=
  have := isProbabilityMeasure_expMeasure hr
  (measurePreserving_eval_infinitePi (fun _ : ℕ => expMeasure r) k).hasLaw

private lemma iIndepFun_wait {r : ℝ} (hr : 0 < r) : iIndepFun wait (expSeq r) :=
  have := isProbabilityMeasure_expMeasure hr
  iIndepFun_infinitePi (P := fun _ : ℕ => expMeasure r) (X := fun _ x => x) fun _ => measurable_id

private lemma measurable_arrivalTime (n : ℕ) : Measurable (PoissonProcess.arrivalTime wait n) := by
  unfold PoissonProcess.arrivalTime
  exact Finset.measurable_sum _ fun i _ => measurable_pi_apply i

private lemma measurable_count (t : ℝ≥0) : Measurable (PoissonProcess.count wait t) := by
  unfold PoissonProcess.count
  exact measurable_ncard.comp (measurable_set_iff.2 fun n => measurableSet_setOfPred.1
    (measurableSet_le (measurable_arrivalTime _) measurable_const))

private lemma measurable_kept (t : ℝ≥0) : Measurable (kept t) := by
  have h (n : ℕ) : MeasurableSet {z : (ℕ → ℝ) × (ℕ → ℝ) |
      (t : ℝ) - PoissonProcess.arrivalTime wait (n + 1) z.1 < z.2 n} :=
    measurableSet_lt (measurable_const.sub ((measurable_arrivalTime _).comp measurable_fst))
      ((measurable_pi_apply n).comp measurable_snd)
  have hF : Measurable fun q : ℕ × ((ℕ → ℝ) × (ℕ → ℝ)) => ∑ n ∈ Finset.range q.1,
      if (t : ℝ) - PoissonProcess.arrivalTime wait (n + 1) q.2.1 < q.2.2 n then 1 else 0 :=
    measurable_from_prod_countable_right fun N => Finset.measurable_sum (Finset.range N) fun n _ =>
      Measurable.ite (h n) measurable_const measurable_const
  have := hF.comp (((measurable_count t).comp measurable_fst).prodMk measurable_id)
  exact this

/-- The generating function of the indicator that an exponential lifetime exceeds `a`. -/
private lemma lintegral_alive {ρ a z : ℝ} (hρ : 0 < ρ) (ha : 0 ≤ a) (hz : 0 ≤ z) :
    ∫⁻ y, ENNReal.ofReal (if a < y then z else 1) ∂expMeasure ρ =
      ENNReal.ofReal (1 - (1 - z) * Real.exp (-(ρ * a))) := by
  have := isProbabilityMeasure_expMeasure hρ
  have h1 : (fun y : ℝ => if a < y then z else 1) = fun y =>
      (Set.Ioi a).indicator (fun _ => z - 1) y + 1 := by
    funext y
    by_cases h : a < y <;> simp [h]
  have hi : Integrable (fun y : ℝ => if a < y then z else 1) (expMeasure ρ) := by
    rw [h1]
    exact ((integrable_const _).indicator measurableSet_Ioi).add (integrable_const _)
  have h0 (y : ℝ) : 0 ≤ if a < y then z else 1 := by split_ifs <;> linarith
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall h0), h1,
    integral_add ((integrable_const _).indicator measurableSet_Ioi) (integrable_const _),
    integral_indicator_const _ measurableSet_Ioi, expMeasure_real_Ioi_of_nonneg hρ ha]
  congr 1
  simp only [smul_eq_mul, integral_const, probReal_univ]
  ring

/-- The generating function of the number of survivors for given waiting times. -/
private lemma lintegral_pow_kept_right {ρ z : ℝ} (hρ : 0 < ρ) (hz : 0 ≤ z) (t : ℝ≥0) {x : ℕ → ℝ}
    (hx : ∀ i, 0 ≤ wait i x) :
    ∫⁻ y, ENNReal.ofReal (z ^ kept t (x, y)) ∂expSeq ρ =
      ∏ n ∈ Finset.range (PoissonProcess.count wait t x), ENNReal.ofReal (1 - (1 - z) *
        Real.exp (-(ρ * max (t - PoissonProcess.arrivalTime wait (n + 1) x) 0))) := by
  have := isProbabilityMeasure_expMeasure hρ
  set f : ℕ → ℝ → ℝ≥0∞ := fun n v => ENNReal.ofReal
    (if (t : ℝ) - PoissonProcess.arrivalTime wait (n + 1) x < v then z else 1) with hf
  have hfm (n : ℕ) : Measurable (f n) :=
    (Measurable.ite measurableSet_Ioi measurable_const measurable_const).ennreal_ofReal
  have h1 (y : ℕ → ℝ) : ENNReal.ofReal (z ^ kept t (x, y)) =
      ∏ n ∈ Finset.range (PoissonProcess.count wait t x), f n (y n) := by
    rw [hf, ← ENNReal.ofReal_prod_of_nonneg fun n _ => by split_ifs <;> linarith, kept,
      ← Finset.prod_pow_eq_pow_sum]
    refine congrArg _ (Finset.prod_congr rfl fun n _ => ?_)
    split_ifs <;> simp
  have hind : iIndepFun (fun n (y : ℕ → ℝ) => f n (y n)) (expSeq ρ) :=
    iIndepFun_infinitePi (P := fun _ : ℕ => expMeasure ρ) hfm
  simp only [h1]
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun _ _ hind
    fun n => (hfm n).comp (measurable_pi_apply n)]
  refine Finset.prod_congr rfl fun n hn => ?_
  have hage : 0 ≤ (t : ℝ) - PoissonProcess.arrivalTime wait (n + 1) x := sub_nonneg.2
    (PoissonProcess.arrivalTime_le_of_lt_count hx (Finset.mem_range.1 hn))
  rw [max_eq_left hage, ← lintegral_alive hρ hage hz]
  exact (hasLaw_wait hρ n).lintegral_comp (hfm n).aemeasurable

private lemma integral_survival {ρ : ℝ} (hρ : 0 < ρ) (z : ℝ) (t : ℝ≥0) :
    ∫ s in (0 : ℝ)..t, (1 - (1 - z) * Real.exp (-(ρ * max (t - s) 0))) =
      t - (1 - z) * ((1 - Real.exp (-(ρ * t))) / ρ) := by
  have h1 : ∫ s in (0 : ℝ)..t, (1 - (1 - z) * Real.exp (-(ρ * max (t - s) 0))) =
      ∫ s in (0 : ℝ)..t, (1 - (1 - z) * Real.exp (-(ρ * (t - s)))) := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le t.coe_nonneg] at hs
    simp only [max_eq_left (sub_nonneg.2 hs.2)]
  have hd (s : ℝ) : HasDerivAt (fun s => s - (1 - z) * (Real.exp (-(ρ * (t - s))) / ρ))
      (1 - (1 - z) * Real.exp (-(ρ * (t - s)))) s := by
    have h3 : HasDerivAt (fun s : ℝ => -(ρ * (t - s))) ρ s := by
      convert ((hasDerivAt_id' s).const_sub (t : ℝ)).const_mul (-ρ) using 1
      · funext s; ring
      · ring
    convert (hasDerivAt_id' s).sub ((h3.exp.div_const ρ).const_mul (1 - z)) using 1
    field_simp
  rw [h1, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp
  ring

/-- The generating function of the number of survivors at time `t`. -/
private lemma lintegral_pow_kept {θ : ℝ≥0} {ρ z : ℝ} (hθ : 0 < θ) (hρ : 0 < ρ) (hz : 0 ≤ z)
    (t : ℝ≥0) :
    ∫⁻ w, ENNReal.ofReal (z ^ kept t w) ∂(expSeq θ).prod (expSeq ρ) =
      ENNReal.ofReal (Real.exp (θ / ρ * (1 - Real.exp (-(ρ * t))) * (z - 1))) := by
  have := isProbabilityMeasure_expSeq (NNReal.coe_pos.2 hθ)
  have := isProbabilityMeasure_expSeq hρ
  have hT := hasLaw_wait (NNReal.coe_pos.2 hθ)
  set g : ℝ → ℝ := fun s => 1 - (1 - z) * Real.exp (-(ρ * max (t - s) 0)) with hg
  have hgc : Continuous g := by fun_prop
  have hg0 (s : ℝ) : 0 ≤ g s := by
    have h1 : Real.exp (-(ρ * max (t - s) 0)) ≤ 1 :=
      Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hρ.le (le_max_right _ _)))
    have h2 := Real.exp_pos (-(ρ * max (t - s) 0))
    simp only [hg]
    nlinarith
  set G := ∫ s in (0 : ℝ)..t, g s with hG
  have h1 : ∫⁻ w, ENNReal.ofReal (z ^ kept t w) ∂(expSeq θ).prod (expSeq ρ) =
      ∫⁻ x, ∏ n ∈ Finset.range (PoissonProcess.count wait t x),
        ENNReal.ofReal (g (PoissonProcess.arrivalTime wait (n + 1) x)) ∂expSeq θ := by
    have hm : Measurable fun w => ENNReal.ofReal (z ^ kept t w) :=
      ((measurable_of_countable fun k : ℕ => z ^ k).comp (measurable_kept t)).ennreal_ofReal
    rw [lintegral_prod _ hm.aemeasurable]
    refine lintegral_congr_ae ?_
    filter_upwards [PoissonProcess.ae_interarrival_pos hθ hT] with x hx
    exact lintegral_pow_kept_right hρ hz t fun i => (hx i).le
  have hcm (n : ℕ) : MeasurableSet (PoissonProcess.count wait t ⁻¹' {n}) :=
    measurable_count t (measurableSet_singleton n)
  have h2 (n : ℕ) : ∫⁻ x in PoissonProcess.count wait t ⁻¹' {n},
      ∏ n ∈ Finset.range (PoissonProcess.count wait t x),
        ENNReal.ofReal (g (PoissonProcess.arrivalTime wait (n + 1) x)) ∂expSeq θ =
      ENNReal.ofReal (Real.exp (-(θ * t)) * θ ^ n * G ^ n / n.factorial) := by
    rw [← PoissonProcess.setLIntegral_prod_arrivalTime hθ hT (iIndepFun_wait hθ) hgc hg0 t n]
    refine setLIntegral_congr_fun (hcm n) fun x hx => ?_
    have hx' : PoissonProcess.count wait t x = n := hx
    simp only [hx']
    exact (Fin.prod_univ_eq_prod_range (fun j => ENNReal.ofReal
      (g (PoissonProcess.arrivalTime wait (j + 1) x))) n).symm
  have hG0 : 0 ≤ G := intervalIntegral.integral_nonneg t.coe_nonneg fun s _ => hg0 s
  have hsum : HasSum (fun n : ℕ => Real.exp (-(θ * t)) * θ ^ n * G ^ n / n.factorial)
      (Real.exp (-(θ * t)) * Real.exp (θ * G)) := by
    have := (NormedSpace.expSeries_div_hasSum_exp (θ * G : ℝ)).mul_left (Real.exp (-(θ * t)))
    rw [← Real.exp_eq_exp_ℝ] at this
    convert this using 1
    funext n
    rw [mul_pow]
    ring
  rw [h1, ← setLIntegral_univ, show (Set.univ : Set (ℕ → ℝ)) =
      ⋃ n : ℕ, PoissonProcess.count wait t ⁻¹' {n} by ext x; simp,
    lintegral_iUnion hcm fun i j hij => Set.disjoint_left.2 fun x hi hj => hij (hi.symm.trans hj),
    tsum_congr h2, ← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsum.summable,
    hsum.tsum_eq, ← Real.exp_add, hG, integral_survival hρ]
  congr 2
  field_simp
  ring

open MathlibExt.Probability
  MathlibExt.Analysis.SpecificLimits.PowerSeriesCoeffEqOfAgreeOnReciprocalsWanted in
/-- Probability measures on `ℕ` with the same generating function on `[0, 1]` are equal. -/
private lemma ext_of_pgf {μ ν : Measure ℕ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ z, 0 ≤ z → z ≤ 1 → pgf id μ z = pgf id ν z) : μ = ν := by
  have hs (m : Measure ℕ) [IsProbabilityMeasure m] (x : ℝ) (hx : |x| < 1) :
      Summable fun n => m.real {n} * x ^ n :=
    .of_norm_bounded (g := fun n => |x| ^ n)
      (summable_geometric_of_lt_one (abs_nonneg x) hx) fun n => by
        rw [norm_mul, norm_pow, Real.norm_of_nonneg measureReal_nonneg, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (pow_nonneg (abs_nonneg x) n) measureReal_le_one
  refine Measure.ext_of_singleton fun n => ?_
  rw [← measureReal_eq_measureReal_iff]
  refine coeff_eq_of_tsum_eq_on_inv_nat_add_two _ _ (hs μ) (hs ν) (fun k => ?_) n
  have hz0 : (0 : ℝ) ≤ 1 / (k + 2) := by positivity
  have hz1 : (1 : ℝ) / (k + 2) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
  have ht (m : Measure ℕ) [IsProbabilityMeasure m] :
      ∑' n, m.real {n} * (1 / (k + 2) : ℝ) ^ n = pgf id m (1 / (k + 2)) := by
    rw [pgf_eq_tsum id m measurable_id (by rwa [abs_of_nonneg hz0])]
    exact tsum_congr fun n => mul_comm _ _
  rw [ht μ, ht ν, h _ hz0 hz1]

open MathlibExt.Probability MathlibExt.Biology.PopulationGenetics.Haldane in
/-- **The number of survivors is Poisson.** For arrivals of rate `θ` started at time `0`, with
independent exponential lifetimes of rate `ρ`, the number of arrivals alive at time `t` has the
Poisson law of mean `(θ / ρ) (1 - e^{-ρ t})`. -/
private lemma hasLaw_kept {θ ρ : ℝ} (hθ : 0 < θ) (hρ : 0 < ρ) (t : ℝ≥0) :
    HasLaw (kept t) (poissonMeasure (θ / ρ * (1 - Real.exp (-(ρ * t)))).toNNReal)
      ((expSeq θ).prod (expSeq ρ)) := by
  have := isProbabilityMeasure_expSeq hθ
  have := isProbabilityMeasure_expSeq hρ
  have hm := measurable_kept t
  have hr : 0 ≤ θ / ρ * (1 - Real.exp (-(ρ * t))) := mul_nonneg (div_pos hθ hρ).le (sub_nonneg.2
    (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hρ.le t.coe_nonneg))))
  have := (Measure.isProbabilityMeasure_map_iff (μ := (expSeq θ).prod (expSeq ρ))
    hm.aemeasurable).2 inferInstance
  refine ⟨hm.aemeasurable, ext_of_pgf fun z hz _ => ?_⟩
  have hp : Measurable fun k : ℕ => z ^ k := measurable_of_countable _
  rw [pgf_poissonMeasure, Real.coe_toNNReal _ hr, pgf]
  simp only [id_eq]
  rw [integral_map hm.aemeasurable hp.aestronglyMeasurable, integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun w => pow_nonneg hz _) (hp.comp hm).aestronglyMeasurable]
  exact (congrArg ENNReal.toReal (lintegral_pow_kept (θ := ⟨θ, hθ.le⟩) hθ hρ hz t)).trans
    (ENNReal.toReal_ofReal (Real.exp_pos _).le)

end Arrivals

/-! ### Sequences: first term and tail -/

section Sequences

variable {α : Type*}

/-- The sequence without its first term. -/
private def tl (x : ℕ → α) (k : ℕ) : α := x (k + 1)

/-- The sequence with a new first term `z`. -/
private def consSeq (z : α) (x : ℕ → α) : ℕ → α
  | 0 => z
  | i + 1 => x i

variable [MeasurableSpace α]

private lemma measurable_tl : Measurable (tl (α := α)) :=
  Measurable.of_eval fun k => measurable_pi_apply (k + 1)

/-- The first term and the tail of an independent sequence are independent. -/
private lemma infinitePi_map_head_tl (μ : ℕ → Measure α) [∀ i, IsProbabilityMeasure (μ i)] :
    (Measure.infinitePi μ).map (fun x => (x 0, tl x)) =
      (μ 0).prod (Measure.infinitePi fun k => μ (k + 1)) := by
  have hφ : Measurable fun v : ({0} : Set ℕ) → α => v ⟨0, rfl⟩ :=
    @measurable_pi_apply ({0} : Set ℕ) (fun _ => α) _ ⟨0, rfl⟩
  have hψ : Measurable fun (v : ({0}ᶜ : Set ℕ) → α) (k : ℕ) => v ⟨k + 1, by simp⟩ :=
    Measurable.of_eval fun k => @measurable_pi_apply ({0}ᶜ : Set ℕ) (fun _ => α) _ ⟨k + 1, by simp⟩
  have h : IndepFun (fun x : ℕ → α => x 0) tl (Measure.infinitePi μ) :=
    ((iIndepFun_infinitePi (P := μ) (X := fun _ x => x) fun _ => measurable_id).indepFun_set
      {0} {0}ᶜ disjoint_compl_right fun i => measurable_pi_apply i).comp hφ hψ
  rw [(indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply 0).aemeasurable
    measurable_tl.aemeasurable).1 h, Measure.infinitePi_map_eval]
  congr 1
  exact Measure.map_infinitePi_infinitePi_of_inj (P := μ) (f := fun k => k + 1)
    (add_left_injective 1)

/-- Infinitely many terms of an i.i.d. sequence lie in a given set of positive measure. -/
private lemma ae_infinite_mem {m : Measure α} [IsProbabilityMeasure m] {A : Set α}
    (hA : MeasurableSet A) (hm : m A ≠ 0) :
    ∀ᵐ x ∂Measure.infinitePi fun _ : ℕ => m, {k | x k ∈ A}.Infinite := by
  set s : ℕ → Set (ℕ → α) := fun k => (fun x => x k) ⁻¹' A
  have hsm (k : ℕ) : MeasurableSet (s k) := measurable_pi_apply k hA
  have hi : iIndepSet s (Measure.infinitePi fun _ : ℕ => m) := by
    rw [iIndepSet_iff_meas_biInter hsm]
    exact fun S => (iIndepFun_infinitePi (P := fun _ : ℕ => m) (X := fun _ x => x)
      fun _ => measurable_id).measure_inter_preimage_eq_mul S (sets := fun _ => A) fun _ _ => hA
  have hs (k : ℕ) : (Measure.infinitePi fun _ : ℕ => m) (s k) = m A :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ => m) k).measure_preimage hA.nullMeasurableSet
  have h1 := measure_limsup_eq_one hsm hi (by
    simpa only [hs] using ENNReal.tsum_const_eq_top_of_ne_zero hm)
  filter_upwards [compl_mem_ae_iff.2 ((prob_compl_eq_zero_iff
    (MeasurableSet.measurableSet_limsup hsm)).2 h1)] with x hx
  rw [compl_compl, Filter.mem_limsup_iff_frequently_mem] at hx
  exact Nat.frequently_atTop_iff_infinite.1 hx

/-- An independent term put in front of an independent sequence gives an independent sequence. -/
private lemma iIndepFun_consSeq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → α} {A : ℕ → Ω → α} (hZ : Measurable Z)
    (hA : ∀ i, Measurable (A i)) (h : IndepFun Z (fun ω i => A i ω) P) (hAi : iIndepFun A P) :
    iIndepFun (fun i ω => consSeq (Z ω) (fun j => A j ω) i) P := by
  have hY (i : ℕ) : Measurable fun ω => consSeq (Z ω) (fun j => A j ω) i := by
    cases i with
    | zero => exact hZ
    | succ i => exact hA i
  have hcons : Measurable fun q : α × (ℕ → α) => consSeq q.1 q.2 := by
    refine Measurable.of_eval fun i => ?_
    cases i with
    | zero => exact measurable_fst
    | succ i => exact (measurable_pi_apply i).comp measurable_snd
  have hAm : Measurable fun ω i => A i ω := Measurable.of_eval hA
  have (i : ℕ) : IsProbabilityMeasure (P.map fun ω => consSeq (Z ω) (fun j => A j ω) i) :=
    (Measure.isProbabilityMeasure_map_iff (hY i).aemeasurable).2 inferInstance
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map hY]
  set μ : ℕ → Measure α := fun i => P.map fun ω => consSeq (Z ω) (fun j => A j ω) i
  have h1 : P.map (fun ω i => consSeq (Z ω) (fun j => A j ω) i) =
      ((P.map Z).prod (P.map fun ω i => A i ω)).map fun q => consSeq q.1 q.2 := by
    rw [← (indepFun_iff_map_prod_eq_prod_map_map hZ.aemeasurable hAm.aemeasurable).1 h,
      Measure.map_map hcons (hZ.prodMk hAm)]
    rfl
  have h2 : Measure.infinitePi μ =
      ((μ 0).prod (Measure.infinitePi fun k => μ (k + 1))).map fun q => consSeq q.1 q.2 := by
    rw [← infinitePi_map_head_tl μ,
      Measure.map_map hcons ((measurable_pi_apply 0).prodMk measurable_tl)]
    conv_lhs => rw [← Measure.map_id (μ := Measure.infinitePi μ)]
    congr 1
    funext x i
    cases i <;> rfl
  rw [h1, h2, hAi.map_fun_eq_infinitePi_map hA]
  rfl

end Sequences

/-! ### The law of one gap pair -/

section GapLaw

/-- The mass of `ancestralGapLaw p` at `(a, b)`. -/
private noncomputable def gapMass (p : ℝ) (a b : ℕ) : ℝ :=
  ((a + b).choose a : ℝ) * p / (2 - p) * ((1 - p) / (2 - p)) ^ (a + b)

private lemma gapMass_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (a b : ℕ) : 0 ≤ gapMass p a b := by
  have : 0 < 2 - p := by linarith
  have : 0 ≤ 1 - p := by linarith
  unfold gapMass
  positivity

private lemma gapMass_comm (p : ℝ) (a b : ℕ) : gapMass p a b = gapMass p b a := by
  rw [gapMass, gapMass, Nat.choose_symm_add, add_comm b a]

private lemma ancestralGapLaw_singleton (p : unitInterval) (a b : ℕ) :
    ancestralGapLaw p {(a, b)} = ENNReal.ofReal (gapMass p a b) := by
  rw [ancestralGapLaw, Measure.sum_smul_dirac_singleton]
  rfl

private lemma hasSum_gapMass {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (a : ℕ) :
    HasSum (gapMass p a) ((1 - p) ^ a * p) := by
  have h2 : 0 < 2 - p := by linarith
  have hr : ‖(1 - p) / (2 - p)‖ < 1 := by
    rw [Real.norm_of_nonneg (div_nonneg (by linarith) h2.le), div_lt_one h2]
    linarith
  have h1 : 1 - (1 - p) / (2 - p) = 1 / (2 - p) := by field_simp; ring
  convert (hasSum_choose_mul_geometric_of_norm_lt_one a hr).mul_right
    (p / (2 - p) * ((1 - p) / (2 - p)) ^ a) using 1
  · funext b
    rw [gapMass, add_comm a b, pow_add]
    ring
  · rw [h1, one_div_pow, one_div_one_div, div_pow, pow_succ]
    field_simp

variable {p : unitInterval}

private lemma map_fst_ancestralGapLaw (hp : 0 < (p : ℝ)) :
    (ancestralGapLaw p).map Prod.fst = geometricMeasure p := by
  have hp0 : p ≠ 0 := fun h => hp.ne' (by rw [h]; rfl)
  refine Measure.ext_of_singleton fun a => ?_
  rw [Measure.map_apply measurable_fst (measurableSet_singleton a), geometricMeasure_singleton hp0,
    ← Measure.tsum_indicator_apply_singleton _ _ (measurable_fst (measurableSet_singleton a)),
    tsum_prod', tsum_eq_single a fun a' ha' => by simp [ha']]
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.indicator_of_mem,
    ancestralGapLaw_singleton]
  have hs := hasSum_gapMass hp p.2.2 a
  rw [← ENNReal.ofReal_tsum_of_nonneg (gapMass_nonneg hp.le p.2.2 a) hs.summable, hs.tsum_eq]

private lemma map_snd_ancestralGapLaw (hp : 0 < (p : ℝ)) :
    (ancestralGapLaw p).map Prod.snd = geometricMeasure p := by
  have h : (ancestralGapLaw p).map Prod.swap = ancestralGapLaw p := by
    refine Measure.ext_of_singleton fun ⟨a, b⟩ => ?_
    have h1 : Prod.swap ⁻¹' {((a, b) : ℕ × ℕ)} = {(b, a)} := by
      ext ⟨c, d⟩
      simp [Prod.ext_iff, and_comm]
    rw [Measure.map_apply measurable_swap (measurableSet_singleton _), h1,
      ancestralGapLaw_singleton, ancestralGapLaw_singleton, gapMass_comm]
  rw [← map_fst_ancestralGapLaw hp]
  conv_rhs => rw [← h, Measure.map_map measurable_fst measurable_swap]
  rfl

private lemma isProbabilityMeasure_ancestralGapLaw (hp : 0 < (p : ℝ)) :
    IsProbabilityMeasure (ancestralGapLaw p) := by
  rw [← Measure.isProbabilityMeasure_map_iff (measurable_fst (α := ℕ) (β := ℕ)).aemeasurable,
    map_fst_ancestralGapLaw hp]
  infer_instance

/-- The masses `gapMass p`, times `G`, are the only solution of these equations. -/
private lemma eq_gapMass_mul {p G : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) {h : ℕ → ℕ → ℝ}
    (h00 : h 0 0 = p ^ 2 * G + (1 - p) ^ 2 * h 0 0)
    (h10 : ∀ a, h (a + 1) 0 = p * (1 - p) * h a 0 + (1 - p) ^ 2 * h (a + 1) 0)
    (h01 : ∀ b, h 0 (b + 1) = p * (1 - p) * h 0 b + (1 - p) ^ 2 * h 0 (b + 1))
    (h11 : ∀ a b, h (a + 1) (b + 1) = p * (1 - p) * (h a (b + 1) + h (a + 1) b) +
      (1 - p) ^ 2 * h (a + 1) (b + 1)) (a b : ℕ) : h a b = gapMass p a b * G := by
  have h2 : 0 < 2 - p := by linarith
  have hc {u v : ℝ} (huv : u = p * (1 - p) * v + (1 - p) ^ 2 * u) : u = (1 - p) / (2 - p) * v := by
    have := mul_left_cancel₀ hp0.ne' (show p * ((2 - p) * u) = p * ((1 - p) * v) by linarith)
    field_simp
    linarith
  have m1 (a : ℕ) : gapMass p (a + 1) 0 = (1 - p) / (2 - p) * gapMass p a 0 := by
    simp only [gapMass, add_zero, Nat.choose_self, pow_succ]
    ring
  have m3 (a b : ℕ) : gapMass p (a + 1) (b + 1) =
      (1 - p) / (2 - p) * (gapMass p a (b + 1) + gapMass p (a + 1) b) := by
    simp only [gapMass]
    rw [show a + 1 + (b + 1) = a + b + 1 + 1 by ring, show a + (b + 1) = a + b + 1 by ring,
      show a + 1 + b = a + b + 1 by ring, Nat.choose_succ_succ', pow_succ _ (a + b + 1)]
    push_cast
    ring
  induction a generalizing b with
  | zero =>
    induction b with
    | zero =>
      have := mul_left_cancel₀ hp0.ne' (show p * ((2 - p) * h 0 0) = p * (p * G) by linarith)
      simp only [gapMass, add_zero, Nat.choose_self, pow_zero, Nat.cast_one, one_mul, mul_one]
      field_simp
      linarith
    | succ b ih => rw [hc (h01 b), ih, gapMass_comm _ 0 (b + 1), m1, gapMass_comm _ b]; ring
  | succ a iha =>
    induction b with
    | zero => rw [hc (h10 a), iha, m1]; ring
    | succ b ih => rw [hc (h11 a b), iha, ih, m3]; ring

end GapLaw

/-! ### Gaps between the double successes of a sequence of pairs -/

section Gaps

/-- The position of the `i`-th double success. -/
private noncomputable def bothAt (x : ℕ → Bool × Bool) (i : ℕ) : ℕ :=
  Nat.nth (fun k => x k = (true, true)) i

/-- The one-sided successes at one position. -/
private def oneSided (c : Bool × Bool) : ℕ × ℕ :=
  (if c = (true, false) then 1 else 0, if c = (false, true) then 1 else 0)

/-- The numbers of one-sided successes before the double success `i`, after the previous one. -/
private noncomputable def gapOf (x : ℕ → Bool × Bool) (i : ℕ) : ℕ × ℕ :=
  ∑ k ∈ Finset.Ico (if i = 0 then 0 else bothAt x (i - 1) + 1) (bothAt x i), oneSided (x k)

private lemma bothAt_tl {x : ℕ → Bool × Bool} (h : {k | x k = (true, true)}.Infinite) (i : ℕ) :
    bothAt x (i + if x 0 = (true, true) then 1 else 0) = bothAt (tl x) i + 1 := by
  have h' : {k | tl x k = (true, true)}.Infinite := by
    rw [← Nat.frequently_atTop_iff_infinite] at h ⊢
    rw [← Filter.map_add_atTop_eq_nat 1] at h
    exact Filter.frequently_map.1 h
  have hc : Nat.count (fun k => x k = (true, true)) (bothAt (tl x) i + 1) =
      i + if x 0 = (true, true) then 1 else 0 := by
    rw [Nat.count_succ']
    exact congrArg (· + _) (Nat.count_nth_of_infinite h' i)
  rw [← hc]
  exact Nat.nth_count (p := fun k => x k = (true, true)) (Nat.nth_mem_of_infinite h' i)

/-- After a double success at position `0` the gaps start afresh. -/
private lemma gapOf_of_both {x : ℕ → Bool × Bool} (h : {k | x k = (true, true)}.Infinite)
    (h0 : x 0 = (true, true)) : gapOf x 0 = 0 ∧ tl (gapOf x) = gapOf (tl x) := by
  have h00 : bothAt x 0 = 0 := Nat.nth_zero_of_zero h0
  have hb (j : ℕ) : bothAt x (j + 1) = bothAt (tl x) j + 1 := by simpa [h0] using bothAt_tl h j
  refine ⟨by simp [gapOf, h00], funext fun i => ?_⟩
  simp only [tl, gapOf, Nat.add_one_sub_one, hb, Nat.succ_ne_zero, ite_false]
  cases i with
  | zero => rw [h00, ite_eq_left rfl, Finset.sum_Ico_add' (fun k => oneSided (x k)) 0 _ 1]
  | succ i =>
    rw [ite_eq_right (Nat.succ_ne_zero i), Nat.add_sub_cancel, hb,
      Finset.sum_Ico_add' (fun k => oneSided (x k)) _ _ 1]

/-- Without a double success at position `0`, that position only adds to the first gap. -/
private lemma gapOf_of_not_both {x : ℕ → Bool × Bool} (h : {k | x k = (true, true)}.Infinite)
    (h0 : x 0 ≠ (true, true)) :
    gapOf x 0 = oneSided (x 0) + gapOf (tl x) 0 ∧ tl (gapOf x) = tl (gapOf (tl x)) := by
  have hb (j : ℕ) : bothAt x j = bothAt (tl x) j + 1 := by simpa [h0] using bothAt_tl h j
  refine ⟨?_, funext fun i => ?_⟩
  · simp only [gapOf, ite_true, hb, tl]
    rw [Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos _),
      Finset.sum_Ico_add' (fun k => oneSided (x k)) 0 _ 1]
  · simp only [tl, gapOf, Nat.succ_ne_zero, ite_false, hb]
    rw [Finset.sum_Ico_add' (fun k => oneSided (x k)) _ _ 1]

private lemma bothAt_eq_iff (x : ℕ → Bool × Bool) (i m : ℕ) : bothAt x i = m ↔
    (x m = (true, true) ∧ Nat.count (fun k => x k = (true, true)) m = i) ∨
      (m = 0 ∧ ∀ m', ¬(x m' = (true, true) ∧ Nat.count (fun k => x k = (true, true)) m' = i)) := by
  have h1 {m : ℕ} (h : x m = (true, true) ∧ Nat.count (fun k => x k = (true, true)) m = i) :
      bothAt x i = m := by
    rw [← h.2]
    exact Nat.nth_count (p := fun k => x k = (true, true)) h.1
  by_cases hex : ∃ m', x m' = (true, true) ∧ Nat.count (fun k => x k = (true, true)) m' = i
  · obtain ⟨m', hm'⟩ := hex
    refine ⟨fun h => .inl ?_, ?_⟩
    · rwa [← h, h1 hm']
    · rintro (h | ⟨-, h⟩)
      · exact h1 h
      · exact absurd hm' (h m')
  · have h0 : bothAt x i = 0 := by
      by_contra h
      have hc (hf : (Set.ofPred fun k => x k = (true, true)).Finite) : i < hf.toFinset.card :=
        Nat.lt_card_toFinset_of_nth_ne_zero h hf
      exact hex ⟨_, Nat.nth_mem i hc, Nat.count_nth hc⟩
    rw [h0]
    exact ⟨fun h => .inr ⟨h.symm, not_exists.1 hex⟩, fun h => h.elim
      (fun h => absurd ⟨m, h⟩ hex) fun h => h.1.symm⟩

private lemma measurable_bothAt (i : ℕ) : Measurable fun x : ℕ → Bool × Bool => bothAt x i := by
  have h1 (k : ℕ) : MeasurableSet {x : ℕ → Bool × Bool | x k = (true, true)} :=
    measurable_pi_apply k (measurableSet_singleton _)
  have h2 (m : ℕ) : Measurable fun x : ℕ → Bool × Bool =>
      Nat.count (fun k => x k = (true, true)) m := by
    induction m with
    | zero => simp
    | succ m ih =>
      simp only [Nat.count_succ]
      exact ih.add (Measurable.ite (h1 m) measurable_const measurable_const)
  have hS (m : ℕ) : MeasurableSet {x : ℕ → Bool × Bool |
      x m = (true, true) ∧ Nat.count (fun k => x k = (true, true)) m = i} :=
    (h1 m).inter (h2 m (measurableSet_singleton i))
  refine measurable_to_countable' fun m => ?_
  have he : (fun x : ℕ → Bool × Bool => bothAt x i) ⁻¹' {m} =
      {x | x m = (true, true) ∧ Nat.count (fun k => x k = (true, true)) m = i} ∪
        ({x | m = 0} ∩ ⋂ m',
          {x | x m' = (true, true) ∧ Nat.count (fun k => x k = (true, true)) m' = i}ᶜ) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, bothAt_eq_iff, Set.mem_union,
      Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff]
  rw [he]
  exact (hS m).union ((MeasurableSet.const _).inter (MeasurableSet.iInter fun m' => (hS m').compl))

private lemma measurable_gapOf : Measurable gapOf := by
  refine Measurable.of_eval fun i => ?_
  have h1 (k : ℕ) : Measurable fun x : ℕ → Bool × Bool => oneSided (x k) :=
    (measurable_of_countable oneSided).comp (measurable_pi_apply k)
  have hF : Measurable fun q : (ℕ × ℕ) × (ℕ → Bool × Bool) =>
      ∑ k ∈ Finset.Ico q.1.1 q.1.2, oneSided (q.2 k) :=
    measurable_from_prod_countable_right fun q =>
      Finset.measurable_sum (Finset.Ico q.1 q.2) fun k _ => h1 k
  have hs : Measurable fun x : ℕ → Bool × Bool => if i = 0 then 0 else bothAt x (i - 1) + 1 := by
    by_cases h : i = 0
    · simp [h]
    · simpa [h] using (measurable_bothAt (i - 1)).add_const 1
  exact hF.comp ((hs.prodMk (measurable_bothAt i)).prodMk measurable_id)

variable {m : Measure (Bool × Bool)} [IsProbabilityMeasure m]

/-- For i.i.d. pairs of law `m`, the probability that the first gap pair is `v` after adding `u`
and that the sequence of the later ones lies in `D`. -/
private noncomputable def gapProb (m : Measure (Bool × Bool)) (D : Set (ℕ → ℕ × ℕ))
    (u v : ℕ × ℕ) : ℝ :=
  (Measure.infinitePi fun _ : ℕ => m).real {x | u + gapOf x 0 = v ∧ tl (gapOf x) ∈ D}

/-- The law of the gaps, split according to the first pair of the sequence. -/
private lemma gapProb_zero (hm : m {(true, true)} ≠ 0) {D : Set (ℕ → ℕ × ℕ)}
    (hD : MeasurableSet D) (v : ℕ × ℕ) :
    gapProb m D 0 v = m.real {(true, true)} * (if 0 = v then
        (Measure.infinitePi fun _ : ℕ => m).real {x | gapOf x ∈ D} else 0) +
      m.real {(true, false)} * gapProb m D (1, 0) v +
      m.real {(false, true)} * gapProb m D (0, 1) v +
      m.real {(false, false)} * gapProb m D 0 v := by
  set μ := Measure.infinitePi fun _ : ℕ => m
  let F : (Bool × Bool) → Set (ℕ → Bool × Bool) := fun c =>
    if c = (true, true) then {y | 0 = v ∧ gapOf y ∈ D}
    else {y | oneSided c + gapOf y 0 = v ∧ tl (gapOf y) ∈ D}
  have hF (c : Bool × Bool) : MeasurableSet (F c) := by
    by_cases hc : c = (true, true)
    · simp only [F, hc, ite_true]
      exact (MeasurableSet.const _).inter (measurable_gapOf hD)
    · simp only [F, hc, ite_false]
      exact (((measurable_of_countable (oneSided c + ·)).comp ((measurable_pi_apply 0).comp
        measurable_gapOf)) (measurableSet_singleton v)).inter
          ((measurable_tl.comp measurable_gapOf) hD)
  have hFS : MeasurableSet {q : (Bool × Bool) × (ℕ → Bool × Bool) | q.2 ∈ F q.1} := by
    have : {q : (Bool × Bool) × (ℕ → Bool × Bool) | q.2 ∈ F q.1} = ⋃ c, {c} ×ˢ F c := by
      ext ⟨c, y⟩
      simp
    rw [this]
    exact MeasurableSet.iUnion fun c => (measurableSet_singleton c).prod (hF c)
  have hae : {x | 0 + gapOf x 0 = v ∧ tl (gapOf x) ∈ D} =ᵐ[μ]
      (fun x : ℕ → Bool × Bool => (x 0, tl x)) ⁻¹' {q | q.2 ∈ F q.1} := by
    filter_upwards [ae_infinite_mem (measurableSet_singleton _) hm] with x hx
    change 0 + gapOf x 0 = v ∧ tl (gapOf x) ∈ D ↔ tl x ∈ F (x 0)
    by_cases h0 : x 0 = (true, true)
    · obtain ⟨h1, h2⟩ := gapOf_of_both hx h0
      simp only [F, h0, ite_true, h1, h2, Set.mem_ofPred_eq, add_zero]
    · obtain ⟨h1, h2⟩ := gapOf_of_not_both hx h0
      simp only [F, h0, ite_false, h1, h2, Set.mem_ofPred_eq, zero_add]
  have hsum : (m.prod μ).real {q | q.2 ∈ F q.1} = ∑ c, m.real {c} * μ.real (F c) := by
    rw [measureReal_def, Measure.prod_apply hFS, lintegral_fintype, ENNReal.toReal_sum fun c _ =>
      ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [ENNReal.toReal_mul, mul_comm]
    rfl
  have h1 : μ.real (F (true, true)) = if 0 = v then μ.real {x | gapOf x ∈ D} else 0 := by
    by_cases hv : 0 = v <;> simp [F, hv]
  conv_lhs => rw [gapProb, measureReal_congr hae, ← map_measureReal_apply
    ((measurable_pi_apply 0).prodMk measurable_tl) hFS, infinitePi_map_head_tl fun _ => m, hsum]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, h1, gapProb]
  simp only [F, oneSided, Prod.mk.injEq, Bool.false_eq_true, Bool.true_eq_false, and_false,
    and_true, ite_true, ite_false, Prod.mk_zero_zero]
  ring

/-- The first gap pair has law `ancestralGapLaw p` and is independent of the later ones. -/
private lemma gapProb_eq {p : unitInterval} (hp : 0 < (p : ℝ))
    (h11 : m.real {(true, true)} = (p : ℝ) ^ 2)
    (h10 : m.real {(true, false)} = (p : ℝ) * (1 - p))
    (h01 : m.real {(false, true)} = (p : ℝ) * (1 - p))
    (h00 : m.real {(false, false)} = (1 - (p : ℝ)) ^ 2) {D : Set (ℕ → ℕ × ℕ)}
    (hD : MeasurableSet D) (a b : ℕ) :
    gapProb m D 0 (a, b) =
      gapMass p a b * (Measure.infinitePi fun _ : ℕ => m).real {x | gapOf x ∈ D} := by
  have hm : m {(true, true)} ≠ 0 := by
    intro h
    rw [measureReal_def, h, ENNReal.toReal_zero] at h11
    exact (pow_pos hp 2).ne h11
  have key := gapProb_zero hm hD
  rw [h11, h10, h01, h00] at key
  have e1 (a b : ℕ) : gapProb m D (1, 0) (a + 1, b) = gapProb m D 0 (a, b) := by
    simp [gapProb, Prod.ext_iff, add_comm 1]
  have e2 (a b : ℕ) : gapProb m D (0, 1) (a, b + 1) = gapProb m D 0 (a, b) := by
    simp [gapProb, Prod.ext_iff, add_comm 1]
  have z1 (b : ℕ) : gapProb m D (1, 0) (0, b) = 0 := by simp [gapProb, Prod.ext_iff]
  have z2 (a : ℕ) : gapProb m D (0, 1) (a, 0) = 0 := by simp [gapProb, Prod.ext_iff]
  refine eq_gapMass_mul (h := fun a b => gapProb m D 0 (a, b)) hp p.2.2 ?_ (fun a => ?_)
    (fun b => ?_) (fun a b => ?_) a b
  · have := key (0, 0)
    rw [z1, z2, ite_eq_left (show (0 : ℕ × ℕ) = (0, 0) from rfl)] at this
    linarith
  · have := key (a + 1, 0)
    rw [e1, z2, ite_eq_right (by simp [Prod.ext_iff])] at this
    linarith
  · have := key (0, b + 1)
    rw [z1, e2, ite_eq_right (by simp [Prod.ext_iff])] at this
    linarith
  · have := key (a + 1, b + 1)
    rw [e1, e2, ite_eq_right (by simp [Prod.ext_iff])] at this
    linarith

/-- **The gaps are i.i.d.** For i.i.d. pairs of independent Bernoulli variables of parameter
`p > 0`, the pairs of numbers of one-sided successes between consecutive double successes are
i.i.d. with law `ancestralGapLaw p`. -/
private lemma map_gapOf {p : unitInterval} (hp : 0 < (p : ℝ))
    (h11 : m.real {(true, true)} = (p : ℝ) ^ 2)
    (h10 : m.real {(true, false)} = (p : ℝ) * (1 - p))
    (h01 : m.real {(false, true)} = (p : ℝ) * (1 - p))
    (h00 : m.real {(false, false)} = (1 - (p : ℝ)) ^ 2) :
    (Measure.infinitePi fun _ : ℕ => m).map gapOf =
      Measure.infinitePi fun _ : ℕ => ancestralGapLaw p := by
  have hQ := isProbabilityMeasure_ancestralGapLaw hp
  set μ := Measure.infinitePi fun _ : ℕ => m with hμ
  have hg0 : Measurable fun x : ℕ → Bool × Bool => gapOf x 0 :=
    (measurable_pi_apply 0).comp measurable_gapOf
  have hstep {D : Set (ℕ → ℕ × ℕ)} (hD : MeasurableSet D) (t : Set (ℕ × ℕ)) :
      μ {x | gapOf x 0 ∈ t ∧ tl (gapOf x) ∈ D} = ancestralGapLaw p t * μ {x | gapOf x ∈ D} := by
    have h : (μ.restrict {x | tl (gapOf x) ∈ D}).map (fun x => gapOf x 0) =
        μ {x | gapOf x ∈ D} • ancestralGapLaw p := by
      refine Measure.ext_of_singleton fun ⟨a, b⟩ => ?_
      have hj := gapProb_eq hp h11 h10 h01 h00 hD a b
      rw [gapProb, ← hμ] at hj
      simp only [zero_add] at hj
      rw [Measure.map_apply hg0 (measurableSet_singleton _),
        Measure.restrict_apply (hg0 (measurableSet_singleton _)), smul_apply, smul_eq_mul,
        ancestralGapLaw_singleton, ← ofReal_measureReal (measure_ne_top μ {x | gapOf x ∈ D}),
        ← ENNReal.ofReal_mul measureReal_nonneg, mul_comm, ← hj,
        ofReal_measureReal (measure_ne_top _ _)]
      rfl
    have h' := congrArg (fun ν => ν t) h
    rw [Measure.map_apply hg0 .of_discrete, Measure.restrict_apply (hg0 .of_discrete),
      smul_apply, smul_eq_mul, mul_comm] at h'
    exact h'
  have hn (n : ℕ) : ∀ t : ℕ → Set (ℕ × ℕ), μ {x | ∀ i < n, gapOf x i ∈ t i} =
      ∏ i ∈ Finset.range n, ancestralGapLaw p (t i) := by
    induction n with
    | zero => intro t; simp
    | succ n ih =>
      intro t
      have hD : MeasurableSet {y : ℕ → ℕ × ℕ | ∀ i < n, y i ∈ t (i + 1)} := by
        have : {y : ℕ → ℕ × ℕ | ∀ i < n, y i ∈ t (i + 1)} =
            ⋂ i ∈ Finset.range n, (fun y => y i) ⁻¹' t (i + 1) := by
          ext y; simp
        rw [this]
        exact Finset.measurableSet_biInter _ fun i _ => measurable_pi_apply i .of_discrete
      have h1 : {x | ∀ i < n + 1, gapOf x i ∈ t i} =
          {x | gapOf x 0 ∈ t 0 ∧ tl (gapOf x) ∈ {y : ℕ → ℕ × ℕ | ∀ i < n, y i ∈ t (i + 1)}} := by
        ext x
        simp only [Set.mem_ofPred_eq, tl, Nat.forall_lt_succ_left]
      rw [h1, hstep hD, Finset.prod_range_succ', mul_comm]
      exact congrArg (· * _) (ih fun i => t (i + 1))
  classical
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  obtain ⟨n, hsn⟩ := s.exists_nat_subset_range
  have h2 : gapOf ⁻¹' (s : Set ℕ).pi t =
      {x | ∀ i < n, gapOf x i ∈ if i ∈ s then t i else Set.univ} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_ofPred_eq]
    refine ⟨fun h i _ => ?_, fun h i hi => by simpa [hi] using h i (Finset.mem_range.1 (hsn hi))⟩
    by_cases hi : i ∈ s
    · simpa [hi] using h i hi
    · simp [hi]
  rw [Measure.map_apply measurable_gapOf (.pi s.countable_toSet fun i _ => ht i), h2,
    hn n fun i => if i ∈ s then t i else Set.univ,
    ← Finset.prod_subset hsn fun i _ hi => by simp [hi]]
  exact Finset.prod_congr rfl fun i hi => by simp [hi]

end Gaps

/-! ### Positions of the shared spacers -/

section Positions

private lemma count_comp_nth (B B' : ℕ → Prop) [DecidablePred B]
    [DecidablePred fun m => B' (Nat.nth B m)] [DecidablePred fun k => B k ∧ B' k] (N : ℕ) :
    Nat.count (fun m => B' (Nat.nth B m)) (Nat.count B N) = Nat.count (fun k => B k ∧ B' k) N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.count_succ, Nat.count_succ, ← ih]
    by_cases hN : B N
    · rw [ite_eq_left hN, Nat.count_succ]
      congr 1
      have e := Nat.nth_count hN
      by_cases hB : B' N
      · rw [ite_eq_left, ite_eq_left ⟨hN, hB⟩]
        rwa [e]
      · rw [ite_eq_right, ite_eq_right fun h => hB h.2]
        rwa [e]
    · simp [hN]

/-- The `i`-th position `n ≥ c` at which the term of `B` of rank `n - c` satisfies `B'` is `c` plus
the rank in `B` of the `i`-th common term of `B` and `B'`. -/
private lemma nth_shared {B B' : ℕ → Prop} [DecidablePred B] (c : ℕ)
    (h : {k | B k ∧ B' k}.Infinite) (i : ℕ) :
    Nat.nth (fun n => c ≤ n ∧ B' (Nat.nth B (n - c))) i =
      c + Nat.count B (Nat.nth (fun k => B k ∧ B' k) i) := by
  classical
  set K := Nat.nth (fun k => B k ∧ B' k) i with hK
  have hKm : B K ∧ B' K := Nat.nth_mem_of_infinite h i
  have hc : Nat.count (fun n => c ≤ n ∧ B' (Nat.nth B (n - c))) (c + Nat.count B K) = i := by
    have h0 : Nat.count (fun n => c ≤ n ∧ B' (Nat.nth B (n - c))) c = 0 := by
      rw [Nat.count_iff_forall_not]
      intro k hk h
      omega
    rw [Nat.count_add, h0, zero_add]
    simp only [Nat.le_add_right, true_and, Nat.add_sub_cancel_left]
    rw [count_comp_nth, hK, Nat.count_nth_of_infinite h]
  conv_lhs => rw [← hc]
  refine Nat.nth_count (p := fun n => c ≤ n ∧ B' (Nat.nth B (n - c))) ⟨Nat.le_add_right _ _, ?_⟩
  rw [Nat.add_sub_cancel_left, Nat.nth_count hKm.1]
  exact hKm.2

/-- For distinct labels, a spacer of one array lies in the other array exactly when it is an
ancestral spacer that survives on both branches. -/
private lemma array_mem_range {ω : Noise} {T : ℝ} (hinj : Function.Injective ω.1) {ℓ ℓ' : Fin 2}
    (hℓ : ℓ ≠ ℓ') (hinf : {k | survivesAncestor ω ℓ' T k}.Infinite) (n : ℕ) :
    array ω ℓ T n ∈ Set.range (array ω ℓ' T) ↔ (survivingInsertions ω ℓ T).card ≤ n ∧
      survivesAncestor ω ℓ' T
        (Nat.nth (survivesAncestor ω ℓ T) (n - (survivingInsertions ω ℓ T).card)) := by
  classical
  have hval : ℓ.val ≠ ℓ'.val := fun h => hℓ (Fin.ext h)
  constructor
  · rintro ⟨m, hm⟩
    simp only [array] at hm
    split_ifs at hm with h1 h2 h2
    · have := congrArg (fun q : Fin 3 × ℕ => q.1.val) (hinj hm)
      simp only at this
      omega
    · simpa using congrArg (fun q : Fin 3 × ℕ => q.1.val) (hinj hm)
    · simpa using congrArg (fun q : Fin 3 × ℕ => q.1.val) (hinj hm)
    · have h3 : Nat.nth (survivesAncestor ω ℓ' T) (m - (survivingInsertions ω ℓ' T).card) =
          Nat.nth (survivesAncestor ω ℓ T) (n - (survivingInsertions ω ℓ T).card) :=
        congrArg Prod.snd (hinj hm)
      exact ⟨not_lt.1 h2, h3 ▸ Nat.nth_mem_of_infinite hinf _⟩
  · rintro ⟨h1, h2⟩
    refine ⟨(survivingInsertions ω ℓ' T).card + Nat.count (survivesAncestor ω ℓ' T)
      (Nat.nth (survivesAncestor ω ℓ T) (n - (survivingInsertions ω ℓ T).card)), ?_⟩
    simp only [array]
    rw [ite_eq_right (by omega), ite_eq_right (not_lt.2 h1), Nat.add_sub_cancel_left,
      Nat.nth_count h2]

private lemma sharedPosition_succ {ω : Noise} {T : ℝ} (hinj : Function.Injective ω.1)
    {ℓ ℓ' : Fin 2} [DecidablePred (survivesAncestor ω ℓ T)] (hℓ : ℓ ≠ ℓ')
    (hinf : {k | survivesAncestor ω ℓ T k ∧ survivesAncestor ω ℓ' T k}.Infinite) (i : ℕ) :
    sharedPosition (array ω ℓ T) (array ω ℓ' T) (i + 1) = (survivingInsertions ω ℓ T).card +
      Nat.count (survivesAncestor ω ℓ T)
        (Nat.nth (fun k => survivesAncestor ω ℓ T k ∧ survivesAncestor ω ℓ' T k) i) + 1 := by
  have hinf' : {k | survivesAncestor ω ℓ' T k}.Infinite :=
    hinf.mono fun k hk => (Set.mem_ofPred_eq ▸ hk : _ ∧ _).2
  simp only [sharedPosition, array_mem_range hinj hℓ hinf']
  rw [nth_shared _ hinf]

/-- The number of terms of `B` before the first common term of `B` and `B'`. -/
private lemma count_nth_zero (B B' : ℕ → Prop) [DecidablePred B] [DecidablePred B'] :
    Nat.count B (Nat.nth (fun k => B k ∧ B' k) 0) =
      ∑ k ∈ Finset.Ico 0 (Nat.nth (fun k => B k ∧ B' k) 0), if B k ∧ ¬B' k then 1 else 0 := by
  rw [Nat.count_eq_card_filter_range, Finset.card_filter, ← Finset.range_eq_Ico]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' := Nat.count_iff_forall_not.1 (Nat.count_nth_zero fun k => B k ∧ B' k) k
    (Finset.mem_range.1 hk)
  by_cases h1 : B k <;> simp_all

/-- The number of terms of `B` before the next common term of `B` and `B'`. -/
private lemma count_nth_succ {B B' : ℕ → Prop} [DecidablePred B] [DecidablePred B']
    (h : {k | B k ∧ B' k}.Infinite) (i : ℕ) :
    Nat.count B (Nat.nth (fun k => B k ∧ B' k) (i + 1)) =
      Nat.count B (Nat.nth (fun k => B k ∧ B' k) i) + 1 +
      ∑ k ∈ Finset.Ico (Nat.nth (fun k => B k ∧ B' k) i + 1)
        (Nat.nth (fun k => B k ∧ B' k) (i + 1)), if B k ∧ ¬B' k then 1 else 0 := by
  set K := Nat.nth (fun k => B k ∧ B' k) i with hK
  set K' := Nat.nth (fun k => B k ∧ B' k) (i + 1) with hK'
  have hlt : K < K' := Nat.nth_strictMono h (Nat.lt_succ_self i)
  have hKm : B K ∧ B' K := Nat.nth_mem_of_infinite h i
  have h1 : Nat.count B K' = Nat.count B (K + 1) +
      ∑ k ∈ Finset.Ico (K + 1) K', if B k then 1 else 0 := by
    simp only [Nat.count_eq_card_filter_range, Finset.card_filter]
    exact (Finset.sum_range_add_sum_Ico _ (Nat.succ_le_of_lt hlt)).symm
  rw [h1, Nat.count_succ, ite_eq_left hKm.1]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_Ico] at hk
  have hk' : ¬(B k ∧ B' k) := fun h' => by
    have := Nat.le_nth_of_lt_nth_succ (p := fun k => B k ∧ B' k) hk.2 h'
    omega
  by_cases h1 : B k <;> simp_all

/-- The shared positions in both arrays, in terms of the ancestral gaps. -/
private lemma sharedPositions_eq {ω : Noise} {T : ℝ} (hinj : Function.Injective ω.1)
    (hinf : {k | survivesAncestor ω 0 T k ∧ survivesAncestor ω 1 T k}.Infinite) :
    (sharedPosition (array ω 0 T) (array ω 1 T) 1 =
        (survivingInsertions ω 0 T).card + (ancestralGap ω T 0).1 + 1 ∧
      sharedPosition (array ω 1 T) (array ω 0 T) 1 =
        (survivingInsertions ω 1 T).card + (ancestralGap ω T 0).2 + 1) ∧
      ∀ i, sharedPosition (array ω 0 T) (array ω 1 T) (i + 2) =
          sharedPosition (array ω 0 T) (array ω 1 T) (i + 1) + (ancestralGap ω T (i + 1)).1 + 1 ∧
        sharedPosition (array ω 1 T) (array ω 0 T) (i + 2) =
          sharedPosition (array ω 1 T) (array ω 0 T) (i + 1) +
            (ancestralGap ω T (i + 1)).2 + 1 := by
  classical
  have hcomm : (fun k => survivesAncestor ω 1 T k ∧ survivesAncestor ω 0 T k) =
      fun k => survivesAncestor ω 0 T k ∧ survivesAncestor ω 1 T k :=
    funext fun k => propext and_comm
  have hinf' : {k | survivesAncestor ω 1 T k ∧ survivesAncestor ω 0 T k}.Infinite := by
    rwa [hcomm]
  have h1 := sharedPosition_succ hinj zero_ne_one hinf
  have h2 := sharedPosition_succ hinj (ℓ := 1) one_ne_zero hinf'
  have h3 := count_nth_zero (survivesAncestor ω 1 T) (survivesAncestor ω 0 T)
  have h4 := count_nth_succ hinf'
  simp only [hcomm] at h2 h3 h4
  refine ⟨⟨?_, ?_⟩, fun i => ⟨?_, ?_⟩⟩
  · rw [h1 0, count_nth_zero]
    rfl
  · rw [h2 0, h3]
    rfl
  · have h5 : (ancestralGap ω T (i + 1)).1 = ∑ k ∈ Finset.Ico (sharedAncestor ω T i + 1)
        (sharedAncestor ω T (i + 1)), if survivesAncestor ω 0 T k ∧ ¬survivesAncestor ω 1 T k
          then 1 else 0 := rfl
    rw [h1 (i + 1), h1 i, count_nth_succ hinf, h5]
    simp only [sharedAncestor]
    ring
  · have h5 : (ancestralGap ω T (i + 1)).2 = ∑ k ∈ Finset.Ico (sharedAncestor ω T i + 1)
        (sharedAncestor ω T (i + 1)), if survivesAncestor ω 1 T k ∧ ¬survivesAncestor ω 0 T k
          then 1 else 0 := rfl
    rw [h2 (i + 1), h2 i, h4, h5]
    simp only [sharedAncestor]
    ring

end Positions

/-! ### The clocks of the model -/

section Clocks

variable {θ ρ : ℝ}

private lemma isProbabilityMeasure_noiseLaw (hθ : 0 < θ) (hρ : 0 < ρ) :
    IsProbabilityMeasure (noiseLaw θ ρ) := by
  have := isProbabilityMeasure_expMeasure hθ
  have := isProbabilityMeasure_expMeasure hρ
  unfold noiseLaw
  infer_instance

private lemma measurePreserving_waits (hθ : 0 < θ) (hρ : 0 < ρ) :
    MeasurePreserving (fun ω : Noise => ω.2.1) (noiseLaw θ ρ)
      (Measure.infinitePi fun _ : Fin 2 × ℕ => expMeasure θ) := by
  have := isProbabilityMeasure_expMeasure hθ
  have := isProbabilityMeasure_expMeasure hρ
  exact measurePreserving_fst.comp measurePreserving_snd

private lemma measurePreserving_lifetimes (hθ : 0 < θ) (hρ : 0 < ρ) :
    MeasurePreserving (fun ω : Noise => ω.2.2) (noiseLaw θ ρ)
      (Measure.infinitePi fun _ : Fin 2 × Fin 2 × ℕ => expMeasure ρ) := by
  have := isProbabilityMeasure_expMeasure hθ
  have := isProbabilityMeasure_expMeasure hρ
  exact measurePreserving_snd.comp measurePreserving_snd

/-- The waiting times and the lifetimes as one family of random variables. -/
private def clock : (Fin 2 × ℕ) ⊕ (Fin 2 × Fin 2 × ℕ) → Noise → ℝ :=
  Sum.elim (fun k ω => ω.2.1 k) fun k ω => ω.2.2 k

private lemma measurable_clock : ∀ j, Measurable (clock j)
  | .inl k => (measurable_pi_apply k).comp (measurable_fst.comp measurable_snd)
  | .inr k => (measurable_pi_apply k).comp (measurable_snd.comp measurable_snd)

private lemma hasLaw_waits (hθ : 0 < θ) (hρ : 0 < ρ) (k : Fin 2 × ℕ) :
    HasLaw (clock (.inl k)) (expMeasure θ) (noiseLaw θ ρ) := by
  have := isProbabilityMeasure_expMeasure hθ
  exact ((measurePreserving_eval_infinitePi (fun _ : Fin 2 × ℕ => expMeasure θ) k).comp
    (measurePreserving_waits hθ hρ)).hasLaw

private lemma hasLaw_lifetimes (hθ : 0 < θ) (hρ : 0 < ρ) (k : Fin 2 × Fin 2 × ℕ) :
    HasLaw (clock (.inr k)) (expMeasure ρ) (noiseLaw θ ρ) := by
  have := isProbabilityMeasure_expMeasure hρ
  exact ((measurePreserving_eval_infinitePi (fun _ : Fin 2 × Fin 2 × ℕ => expMeasure ρ) k).comp
    (measurePreserving_lifetimes hθ hρ)).hasLaw

private lemma iIndepFun_clock (hθ : 0 < θ) (hρ : 0 < ρ) : iIndepFun clock (noiseLaw θ ρ) := by
  have := isProbabilityMeasure_expMeasure hθ
  have := isProbabilityMeasure_expMeasure hρ
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro s t ht
  have e : ⋂ j ∈ s, clock j ⁻¹' t j = Set.univ ×ˢ
      ((s.toLeft : Set (Fin 2 × ℕ)).pi (fun i => t (.inl i)) ×ˢ
        (s.toRight : Set (Fin 2 × Fin 2 × ℕ)).pi fun i => t (.inr i)) := by
    ext ω
    simp [clock, Set.mem_pi]
  have hl (i) (hi : i ∈ s.toLeft) :
      noiseLaw θ ρ (clock (.inl i) ⁻¹' t (.inl i)) = expMeasure θ (t (.inl i)) :=
    (hasLaw_waits hθ hρ i).measure_eq (p := (· ∈ t (.inl i))) (ht _ (Finset.mem_toLeft.1 hi))
  have hr (i) (hi : i ∈ s.toRight) :
      noiseLaw θ ρ (clock (.inr i) ⁻¹' t (.inr i)) = expMeasure ρ (t (.inr i)) :=
    (hasLaw_lifetimes hθ hρ i).measure_eq (p := (· ∈ t (.inr i))) (ht _ (Finset.mem_toRight.1 hi))
  rw [e, Finset.prod_sum_eq_prod_toLeft_mul_prod_toRight, Finset.prod_congr rfl hl,
    Finset.prod_congr rfl hr, noiseLaw, Measure.prod_prod, Measure.prod_prod, measure_univ, one_mul,
    Measure.infinitePi_pi _ fun i hi => ht _ (Finset.mem_toLeft.1 hi),
    Measure.infinitePi_pi _ fun i hi => ht _ (Finset.mem_toRight.1 hi)]

/-- The block of a clock: `0` and `1` for the insertions of the two branches, `2` for the
ancestral spacers. -/
private def block : (Fin 2 × ℕ) ⊕ (Fin 2 × Fin 2 × ℕ) → Fin 3 :=
  Sum.elim (fun k => k.1.castSucc) fun k => if k.2.1 = 1 then k.1.castSucc else 2

/-- The σ-algebra generated by the clocks of a set of blocks. -/
private abbrev blockSpace (B : Set (Fin 3)) : MeasurableSpace Noise :=
  ⨆ j ∈ block ⁻¹' B, MeasurableSpace.comap (clock j) inferInstance

private lemma measurable_clock_blockSpace {B : Set (Fin 3)}
    {j : (Fin 2 × ℕ) ⊕ (Fin 2 × Fin 2 × ℕ)} (hj : block j ∈ B) :
    Measurable[blockSpace B] (clock j) :=
  measurable_iff_comap_le.2 (le_iSup₂ (f := fun j (_ : j ∈ block ⁻¹' B) =>
    MeasurableSpace.comap (clock j) inferInstance) j hj)

private lemma measurable_of_eval_blockSpace {B : Set (Fin 3)} {δ β : Type*} [MeasurableSpace β]
    {f : Noise → δ → β} (h : ∀ a, Measurable[blockSpace B] fun ω => f ω a) :
    Measurable[blockSpace B] f :=
  @Measurable.of_eval _ _ _ (blockSpace B) _ _ h

private lemma blockSpace_le (B : Set (Fin 3)) :
    blockSpace B ≤ (inferInstance : MeasurableSpace Noise) :=
  iSup₂_le fun j _ => (measurable_clock j).comap_le

/-- The waiting times and the lifetimes of the insertions on branch `ℓ`. -/
private def inserted (ℓ : Fin 2) (ω : Noise) : (ℕ → ℝ) × (ℕ → ℝ) :=
  (fun k => ω.2.1 (ℓ, k), fun k => ω.2.2 (ℓ, 1, k))

/-- The survival until `T` of two spacers with lifetimes `v 0` and `v 1`. -/
private noncomputable def alivePair (T : ℝ) (v : Fin 2 → ℝ) : Bool × Bool :=
  (decide (T < v 0), decide (T < v 1))

/-- The survival of the ancestral spacers on the two branches. -/
private noncomputable def survival (T : ℝ) (ω : Noise) (k : ℕ) : Bool × Bool :=
  alivePair T fun i => ω.2.2 (i, 0, k)

private lemma measurable_alivePair (T : ℝ) : Measurable (alivePair T) := by
  have h : Measurable fun x : ℝ => decide (T < x) := measurable_to_bool (by
    convert (measurableSet_Ioi : MeasurableSet (Set.Ioi T)) using 1
    ext x
    simp)
  exact (h.comp (measurable_pi_apply 0)).prodMk (h.comp (measurable_pi_apply 1))

private lemma measurable_inserted_blockSpace {ℓ : Fin 2} {B : Set (Fin 3)}
    (hB : ℓ.castSucc ∈ B) : Measurable[blockSpace B] (inserted ℓ) :=
  Measurable.prodMk
    (measurable_of_eval_blockSpace fun k => measurable_clock_blockSpace (j := .inl (ℓ, k)) hB)
    (measurable_of_eval_blockSpace fun k => measurable_clock_blockSpace (j := .inr (ℓ, 1, k)) hB)

private lemma measurable_survival_blockSpace (T : ℝ) {B : Set (Fin 3)} (hB : 2 ∈ B) :
    Measurable[blockSpace B] (survival T) :=
  measurable_of_eval_blockSpace fun k => (measurable_alivePair T).comp
    (measurable_of_eval_blockSpace fun i => measurable_clock_blockSpace (j := .inr (i, 0, k)) hB)

private lemma measurable_inserted (ℓ : Fin 2) : Measurable (inserted ℓ) :=
  (measurable_inserted_blockSpace (Set.mem_univ _)).mono (blockSpace_le _) le_rfl

private lemma measurable_survival (T : ℝ) : Measurable (survival T) :=
  (measurable_survival_blockSpace T (Set.mem_univ _)).mono (blockSpace_le _) le_rfl

/-- The insertions of the two branches are independent. -/
private lemma iIndepFun_inserted (hθ : 0 < θ) (hρ : 0 < ρ) :
    iIndepFun inserted (noiseLaw θ ρ) := by
  have := isProbabilityMeasure_noiseLaw hθ hρ
  rw [iIndepFun_iff_iIndep]
  exact iIndep_of_iIndep_of_le (CDIS.iIndep_biSup_of_pairwise_disjoint
    (fun j => (measurable_clock j).comap_le) (iIndepFun_clock hθ hρ).iIndep
    (S := fun ℓ : Fin 2 => block ⁻¹' {ℓ.castSucc})
    fun i j hij => Disjoint.preimage _ (by simpa using hij))
    fun ℓ => (measurable_inserted_blockSpace (Set.mem_singleton _)).comap_le

/-- The insertions are independent of the survival of the ancestral spacers. -/
private lemma indepFun_inserted_survival (hθ : 0 < θ) (hρ : 0 < ρ) (T : ℝ) :
    IndepFun (fun ω ℓ => inserted ℓ ω) (survival T) (noiseLaw θ ρ) := by
  rw [IndepFun_iff_Indep]
  refine indep_of_indep_of_le_left (indep_of_indep_of_le_right (indep_iSup_of_disjoint
    (fun j => (measurable_clock j).comap_le) (iIndepFun_clock hθ hρ).iIndep
    ((disjoint_compl_left (a := ({2} : Set (Fin 3)))).preimage block))
    (measurable_survival_blockSpace T (Set.mem_singleton _)).comap_le) ?_
  refine (measurable_of_eval_blockSpace fun ℓ => measurable_inserted_blockSpace ?_).comap_le
  fin_cases ℓ <;> simp

private lemma hasLaw_inserted (hθ : 0 < θ) (hρ : 0 < ρ) (ℓ : Fin 2) :
    HasLaw (inserted ℓ) ((expSeq θ).prod (expSeq ρ)) (noiseLaw θ ρ) := by
  have := isProbabilityMeasure_expMeasure hθ
  have := isProbabilityMeasure_expMeasure hρ
  have := isProbabilityMeasure_expSeq hθ
  have := isProbabilityMeasure_expSeq hρ
  have h1 : MeasurePreserving (fun (w : Fin 2 × ℕ → ℝ) (k : ℕ) => w (ℓ, k))
      (Measure.infinitePi fun _ : Fin 2 × ℕ => expMeasure θ) (expSeq θ) :=
    ⟨by fun_prop, Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : Fin 2 × ℕ => expMeasure θ)
      (f := fun k : ℕ => (ℓ, k)) fun a b h => congrArg Prod.snd h⟩
  have h2 : MeasurePreserving (fun (w : Fin 2 × Fin 2 × ℕ → ℝ) (k : ℕ) => w (ℓ, 1, k))
      (Measure.infinitePi fun _ : Fin 2 × Fin 2 × ℕ => expMeasure ρ) (expSeq ρ) :=
    ⟨by fun_prop, Measure.map_infinitePi_infinitePi_of_inj
      (P := fun _ : Fin 2 × Fin 2 × ℕ => expMeasure ρ) (f := fun k : ℕ => (ℓ, 1, k))
      fun a b h => congrArg (fun q => q.2.2) h⟩
  exact ((h1.prod h2).comp measurePreserving_snd).hasLaw

/-- The law of the survival of one ancestral spacer on the two branches. -/
private noncomputable def pairLaw (ρ T : ℝ) : Measure (Bool × Bool) :=
  (Measure.infinitePi fun _ : Fin 2 => expMeasure ρ).map (alivePair T)

private lemma isProbabilityMeasure_pairLaw (hρ : 0 < ρ) (T : ℝ) :
    IsProbabilityMeasure (pairLaw ρ T) := by
  have := isProbabilityMeasure_expMeasure hρ
  exact (Measure.isProbabilityMeasure_map_iff (measurable_alivePair T).aemeasurable).2 inferInstance

private lemma hasLaw_survival (hθ : 0 < θ) (hρ : 0 < ρ) (T : ℝ) :
    HasLaw (survival T) (Measure.infinitePi fun _ : ℕ => pairLaw ρ T) (noiseLaw θ ρ) := by
  have := isProbabilityMeasure_expMeasure hρ
  have h1 : MeasurePreserving
      (fun (w : Fin 2 × Fin 2 × ℕ → ℝ) (q : ℕ × Fin 2) => w (q.2, 0, q.1))
      (Measure.infinitePi fun _ : Fin 2 × Fin 2 × ℕ => expMeasure ρ)
      (Measure.infinitePi fun _ : ℕ × Fin 2 => expMeasure ρ) :=
    ⟨by fun_prop, Measure.map_infinitePi_infinitePi_of_inj
      (P := fun _ : Fin 2 × Fin 2 × ℕ => expMeasure ρ) (f := fun q : ℕ × Fin 2 => (q.2, 0, q.1))
      fun a b h => Prod.ext (congrArg (fun q => q.2.2) h) (congrArg Prod.fst h)⟩
  have h2 : MeasurePreserving (MeasurableEquiv.curry ℕ (Fin 2) ℝ)
      (Measure.infinitePi fun _ : ℕ × Fin 2 => expMeasure ρ)
      (Measure.infinitePi fun _ : ℕ => Measure.infinitePi fun _ : Fin 2 => expMeasure ρ) :=
    ⟨MeasurableEquiv.measurable _, Measure.infinitePi_map_curry
      fun (_ : ℕ) (_ : Fin 2) => expMeasure ρ⟩
  have h3 : MeasurePreserving (fun (y : ℕ → Fin 2 → ℝ) (k : ℕ) => alivePair T (y k))
      (Measure.infinitePi fun _ : ℕ => Measure.infinitePi fun _ : Fin 2 => expMeasure ρ)
      (Measure.infinitePi fun _ : ℕ => pairLaw ρ T) :=
    ⟨Measurable.of_eval fun k => (measurable_alivePair T).comp (measurable_pi_apply k),
      Measure.infinitePi_map_pi _ fun _ => measurable_alivePair T⟩
  exact (h3.comp (h2.comp (h1.comp (measurePreserving_lifetimes hθ hρ)))).hasLaw

private lemma pairLaw_real_singleton (hρ : 0 < ρ) {T : ℝ} (hT : 0 ≤ T) (a b : Bool) :
    (pairLaw ρ T).real {(a, b)} =
      (if a = true then Real.exp (-(ρ * T)) else 1 - Real.exp (-(ρ * T))) *
        (if b = true then Real.exp (-(ρ * T)) else 1 - Real.exp (-(ρ * T))) := by
  have := isProbabilityMeasure_expMeasure hρ
  have hE (c : Bool) : (expMeasure ρ).real (if c = true then Set.Ioi T else Set.Iic T) =
      if c = true then Real.exp (-(ρ * T)) else 1 - Real.exp (-(ρ * T)) := by
    rw [← expMeasure_real_Ioi_of_nonneg hρ hT]
    cases c
    · simp only [Bool.false_eq_true, ite_false]
      rw [← Set.compl_Ioi, measureReal_compl measurableSet_Ioi, probReal_univ]
    · simp
  have h1 : alivePair T ⁻¹' {(a, b)} = Set.univ.pi fun i : Fin 2 =>
      if (![a, b] i) = true then Set.Ioi T else Set.Iic T := by
    ext v
    cases a <;> cases b <;> simp [alivePair, Set.mem_pi, Fin.forall_fin_two]
  rw [pairLaw, map_measureReal_apply (measurable_alivePair T) (measurableSet_singleton _), h1,
    Measure.infinitePi_eq_pi, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod,
    Fin.prod_univ_two, ← hE a, ← hE b]
  rfl

private lemma hasLaw_gapOf_survival (hθ : 0 < θ) (hρ : 0 < ρ) {T : ℝ} (hT : 0 ≤ T)
    {p : unitInterval} (hp : (p : ℝ) = Real.exp (-ρ * T)) :
    HasLaw (fun ω => gapOf (survival T ω)) (Measure.infinitePi fun _ : ℕ => ancestralGapLaw p)
      (noiseLaw θ ρ) := by
  have := isProbabilityMeasure_pairLaw hρ T
  have hm := pairLaw_real_singleton hρ hT
  rw [← neg_mul, ← hp] at hm
  have h : HasLaw gapOf (Measure.infinitePi fun _ : ℕ => ancestralGapLaw p)
      (Measure.infinitePi fun _ : ℕ => pairLaw ρ T) :=
    ⟨measurable_gapOf.aemeasurable, map_gapOf (hp ▸ Real.exp_pos _)
      (by rw [hm]; simp [sq]) (by rw [hm]; simp) (by rw [hm]; simp [mul_comm])
      (by rw [hm]; simp [sq])⟩
  exact h.comp (hasLaw_survival hθ hρ T)

end Clocks

/-! ### Almost sure properties -/

section AlmostSure

/-- An independent family with a common atomless law has distinct terms almost surely. -/
private lemma ae_injective_infinitePi {ι α : Type*} [Countable ι] [MeasurableSpace α]
    [MeasurableEq α] {m : Measure α} [IsProbabilityMeasure m] [NullSingletonClass m] :
    ∀ᵐ x ∂Measure.infinitePi fun _ : ι => m, Function.Injective x := by
  have h (i j : ι) : ∀ᵐ x ∂Measure.infinitePi fun _ : ι => m, x i = x j → i = j := by
    by_cases hij : i = j
    · exact Filter.Eventually.of_forall fun _ _ => hij
    have hD : MeasurableSet {q : α × α | q.1 = q.2} := measurableSet_diagonal
    have h0 : (m.prod m) {q : α × α | q.1 = q.2} = 0 := by
      rw [Measure.prod_apply hD]
      simp
    rw [← Measure.infinitePi_map_eval_prod (P := fun _ : ι => m) hij,
      Measure.map_apply (by fun_prop) hD] at h0
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with x hx hx'
    exact absurd hx' hx
  filter_upwards [ae_all_iff.2 fun i => ae_all_iff.2 (h i)] with x hx i j hij
  exact hx i j hij

private lemma ae_pos_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    {r : ℝ} (hr : 0 < r) (hX : HasLaw X (expMeasure r) P) : ∀ᵐ ω ∂P, 0 < X ω := by
  filter_upwards [PoissonProcess.ae_interarrival_pos (T := fun _ => X) (r := ⟨r, hr.le⟩) hr
    fun _ => hX] with ω hω
  exact hω 0

/-- Sums of i.i.d. exponential waiting times tend to infinity almost surely. -/
private lemma ae_tendsto_arrivalTime {θ : ℝ} (hθ : 0 < θ) : ∀ᵐ x ∂expSeq θ,
    Filter.Tendsto (fun n => PoissonProcess.arrivalTime wait n x) Filter.atTop Filter.atTop := by
  have := isProbabilityMeasure_expSeq hθ
  have hm : Measurable fun v : ℝ => max v 0 := by fun_prop
  have hpos (k : ℕ) := ae_pos_of_hasLaw hθ (hasLaw_wait hθ k)
  let p : RenewalProcess (expSeq θ) :=
    { gap := fun k x => max (wait k x) 0
      measurable_gap := fun k => hm.comp (measurable_pi_apply k)
      gap_nonneg := fun _ _ => le_max_right _ _
      indep_gap := (iIndepFun_wait hθ).comp (fun _ v => max v 0) fun _ => hm
      identDistrib_gap := fun k =>
        ((hasLaw_wait hθ k).identDistrib (hasLaw_wait hθ 0)).comp hm
      measure_gap_pos := pos_iff_ne_zero.2 (frequently_ae_iff.1
        ((hpos 0).mono fun _ => lt_max_of_lt_left).frequently) }
  filter_upwards [p.ae_tendsto_arrivalTime, ae_all_iff.2 hpos] with x hx hx0
  exact hx.congr fun n => Finset.sum_congr rfl fun k _ => max_eq_left (hx0 k).le

end AlmostSure

/-! ### The arrays in terms of the clocks -/

section Arrays

variable {T : ℝ} {ω : Noise}

private lemma survival_eq_iff (k : ℕ) : survival T ω k = (true, true) ↔
    survivesAncestor ω 0 T k ∧ survivesAncestor ω 1 T k := by
  simp [survival, alivePair, survivesAncestor]

private lemma ancestralGap_eq (T : ℝ) (ω : Noise) (i : ℕ) :
    ancestralGap ω T i = gapOf (survival T ω) i := by
  have h (j : ℕ) : bothAt (survival T ω) j = sharedAncestor ω T j := by
    simp only [bothAt, sharedAncestor, survival_eq_iff]
  simp only [ancestralGap, gapOf, h]
  rw [Prod.ext_iff]
  simp only [Prod.fst_sum, Prod.snd_sum]
  constructor <;> refine Finset.sum_congr rfl fun k _ => ?_ <;>
    simp [oneSided, survival, alivePair, survivesAncestor, and_comm]

variable {ℓ : Fin 2} (hT : 0 ≤ T) (hpos : ∀ k, 0 < ω.2.1 (ℓ, k))
  (hlim : Filter.Tendsto (insertionTime ω ℓ) Filter.atTop Filter.atTop)

include hpos hlim

private lemma birthCount_eq :
    birthCount ω ℓ T = PoissonProcess.count wait ⟨T, hT⟩ (inserted ℓ ω).1 := by
  classical
  have h : ∃ n, T < insertionTime ω ℓ n := (hlim.eventually_gt_atTop T).exists
  rw [birthCount, dite_eq_left h]
  refine (PoissonProcess.count_of_gap wait ⟨T, hT⟩ (inserted ℓ ω).1 (fun k => (hpos k).le) _
    ⟨?_, Nat.find_spec h⟩).symm
  rcases hn : Nat.find h with _ | n
  · rw [PoissonProcess.arrivalTime_zero]
    exact hT
  · exact not_lt.1 (Nat.find_min h (m := n) (by omega))

private lemma card_survivingInsertions_eq :
    (survivingInsertions ω ℓ T).card = kept ⟨T, hT⟩ (inserted ℓ ω) := by
  classical
  rw [survivingInsertions, birthCount_eq hT hpos hlim, Finset.card_filter]
  unfold kept
  congr 1

end Arrays

/-- Adding an independent pair to the first of a sequence of independent pairs, and `(1, 1)` to
each of them, keeps the sequence independent. -/
private lemma iIndepFun_increments {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℕ × ℕ} {A : ℕ → Ω → ℕ × ℕ} (hZ : Measurable Z)
    (hA : ∀ i, Measurable (A i)) (h : IndepFun Z (fun ω i => A i ω) P) (hAi : iIndepFun A P) :
    iIndepFun (fun i ω => (if i = 0 then Z ω else 0) + A i ω + (1, 1)) P := by
  set Y : ℕ → Ω → ℕ × ℕ := fun i ω => consSeq (Z ω) (fun j => A j ω) i
  have hYm (i : ℕ) : Measurable (Y i) := by
    cases i with
    | zero => exact hZ
    | succ i => exact hA i
  let S : ℕ → Set ℕ := fun i => if i = 0 then {0, 1} else {i + 1}
  have hS : Pairwise (Function.onFun Disjoint S) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro k hk hk'
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;>
      simp only [S, hi, hj, ite_true, ite_false, Set.mem_insert_iff, Set.mem_singleton_iff]
        at hk hk' <;> omega
  rw [iIndepFun_iff_iIndep]
  refine iIndep_of_iIndep_of_le (CDIS.iIndep_biSup_of_pairwise_disjoint
    (fun j => (hYm j).comap_le) (iIndepFun_consSeq hZ hA h hAi).iIndep hS)
    fun i => Measurable.comap_le ?_
  have hm {j : ℕ} (hj : j ∈ S i) :
      Measurable[⨆ j ∈ S i, MeasurableSpace.comap (Y j) inferInstance] (Y j) :=
    measurable_iff_comap_le.2 (le_iSup₂ (f := fun j (_ : j ∈ S i) =>
      MeasurableSpace.comap (Y j) inferInstance) j hj)
  have hAS : Measurable[⨆ j ∈ S i, MeasurableSpace.comap (Y j) inferInstance] (A i) :=
    hm (j := i + 1) (by by_cases hi : i = 0 <;> simp [S, hi])
  by_cases hi : i = 0
  · have hZS : Measurable[⨆ j ∈ S i, MeasurableSpace.comap (Y j) inferInstance] Z :=
      hm (j := 0) (by simp [S, hi])
    simp only [hi, ite_true] at hZS hAS ⊢
    exact (measurable_of_countable fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.1 + q.2 + (1, 1)).comp
      (hZS.prodMk hAS)
  · simp only [hi, ite_false]
    exact (measurable_of_countable fun q : ℕ × ℕ => 0 + q + (1, 1)).comp hAS

/-- **Distribution of shared-spacer positions in two CRISPR arrays.**
Start from the i.i.d. uniform equilibrium array, evolve independently down two branches
of length `T ≥ 0` with insertion rate `θ > 0` and independent per-spacer loss rate `ρ > 0`.
The leaf distance is `2 * T`. The primitive law `noiseLaw θ ρ` supplies exponential
waiting times for insertions and independent exponential lifetimes for all spacers.
An insertion at time `u` survives exactly when its lifetime exceeds `T - u`.
The common ancestor is sampled from `π`, using the source's equilibrium Lemma 2.2
to pass from the root to that ancestor. Thus exponential ancestral survival and the
Poisson count of surviving insertions are conclusions about the constructed arrays.

Almost surely clocks are positive, insertion times tend to infinity, all labels are
distinct, there are infinitely many shared ancestral spacers, and the shared positions
`V`, `W` increase strictly from zero. Here `p = exp (-ρ * T)` as specified by `hp`.
The ancestral count pairs `A i = (Aᵢ₊₁,Bᵢ₊₁)` are i.i.d. with law `ancestralGapLaw p`.
The two Poisson counts are independent of that entire family. Pair-valued position
increments are independent; the first shifted increment has law `(C₁+A₁,C₂+B₁)`,
and each subsequent shifted increment has law `(Aᵢ,Bᵢ)`.
Both ancestral-count marginals are geometric on `ℕ` with mass `p * (1 - p) ^ a`.
Subsequent marginal position gaps have the corresponding geometric law on the positive
integers. The entire subsequent pair-gap family has a product law depending only on `p`,
hence on `ρ,T`, and not on `θ`. The case `T = 0` is included.

Source: Franz Baumdicker, Ariana M. I. Huebner and Peter Pfaffelhuber,
"The independent loss model with ordered insertions for the evolution of CRISPR spacers",
Theoretical Population Biology 119 (2018), 72–82,
https://doi.org/10.1016/j.tpb.2017.11.001.
Numbering follows arXiv:1703.00220: Definitions 2.1, 2.5 and 2.7,
Lemma 2.2, Theorem 1 and Remarks 3.1 and 3.3. The shifts by one count the shared spacer
itself; the proof of Theorem 1 counts the intervening spacers. The source does not prove the
probability-measure clauses, the almost-sure clauses other than distinct labels, or the Poisson
law of `birthCount`. -/
theorem shared_spacer_gap_laws (θ ρ T : ℝ) (hθ : 0 < θ) (hρ : 0 < ρ)
    (hT : 0 ≤ T) (p : unitInterval) (hp : (p : ℝ) = Real.exp (-ρ * T)) :
    let ν := Real.toNNReal (θ / ρ * (1 - (p : ℝ)))
    let P := noiseLaw θ ρ
    let V := fun ω i => sharedPosition (array ω 0 T) (array ω 1 T) i
    let W := fun ω i => sharedPosition (array ω 1 T) (array ω 0 T) i
    let A := fun i ω => ancestralGap ω T i
    let C := fun ℓ (ω : Noise) => (survivingInsertions ω ℓ T).card
    IsProbabilityMeasure P ∧
    IsProbabilityMeasure (ancestralGapLaw p) ∧
    (∀ᵐ ω ∂P,
      (∀ k : Fin 2 × ℕ, 0 < ω.2.1 k) ∧
      (∀ k : Fin 2 × Fin 2 × ℕ, 0 < ω.2.2 k) ∧
      (∀ ℓ : Fin 2, Filter.Tendsto (insertionTime ω ℓ) Filter.atTop Filter.atTop) ∧
      Function.Injective ω.1 ∧
      Set.Infinite {k | survivesAncestor ω 0 T k ∧ survivesAncestor ω 1 T k} ∧
      StrictMono (V ω) ∧ StrictMono (W ω) ∧ V ω 0 = 0 ∧ W ω 0 = 0) ∧
    (∀ ℓ : Fin 2, ∀ k : ℕ,
      P.real {ω | survivesAncestor ω ℓ T k} = (p : ℝ)) ∧
    (∀ ℓ : Fin 2,
      HasLaw (fun ω => birthCount ω ℓ T) (poissonMeasure (Real.toNNReal (θ * T))) P) ∧
    iIndepFun A P ∧
    (∀ i : ℕ, HasLaw (A i) (ancestralGapLaw p) P) ∧
    (∀ i a b : ℕ, P.real {ω | A i ω = (a, b)} =
      ((a + b).choose a : ℝ) * (p : ℝ) / (2 - (p : ℝ)) *
        ((1 - (p : ℝ)) / (2 - (p : ℝ))) ^ (a + b)) ∧
    iIndepFun C P ∧
    (∀ ℓ : Fin 2, HasLaw (C ℓ) (poissonMeasure ν) P) ∧
    IndepFun (fun ω ℓ => C ℓ ω) (fun ω i => A i ω) P ∧
    iIndepFun (fun i ω => (V ω (i + 1) - V ω i, W ω (i + 1) - W ω i)) P ∧
    IdentDistrib (fun ω => (V ω 1 - 1, W ω 1 - 1))
      (fun ω => (C 0 ω + (A 0 ω).1, C 1 ω + (A 0 ω).2)) P P ∧
    (∀ i : ℕ, 2 ≤ i →
      IdentDistrib (fun ω => (V ω i - V ω (i - 1) - 1, W ω i - W ω (i - 1) - 1))
        (A (i - 1)) P P) ∧
    (∀ i : ℕ,
      HasLaw (fun ω => (A i ω).1) (geometricMeasure p) P ∧
      HasLaw (fun ω => (A i ω).2) (geometricMeasure p) P ∧
      ∀ a : ℕ, P.real {ω | (A i ω).1 = a} = (p : ℝ) * (1 - (p : ℝ)) ^ a ∧
        P.real {ω | (A i ω).2 = a} = (p : ℝ) * (1 - (p : ℝ)) ^ a) ∧
    (∀ i : ℕ, 2 ≤ i →
      HasLaw (fun ω => V ω i - V ω (i - 1))
        (Measure.map (fun a : ℕ => a + 1) (geometricMeasure p)) P ∧
      HasLaw (fun ω => W ω i - W ω (i - 1))
        (Measure.map (fun a : ℕ => a + 1) (geometricMeasure p)) P ∧
      ∀ a : ℕ, P.real {ω | V ω i - V ω (i - 1) = a + 1} =
          (p : ℝ) * (1 - (p : ℝ)) ^ a ∧
        P.real {ω | W ω i - W ω (i - 1) = a + 1} =
          (p : ℝ) * (1 - (p : ℝ)) ^ a) ∧
    HasLaw (fun ω => fun i : ℕ =>
      (V ω (i + 2) - V ω (i + 1), W ω (i + 2) - W ω (i + 1)))
      (Measure.infinitePi (fun _ : ℕ =>
        Measure.map (fun x : ℕ × ℕ => (x.1 + 1, x.2 + 1)) (ancestralGapLaw p))) P := by
  intro ν P V W A C
  have hp0 : 0 < (p : ℝ) := hp ▸ Real.exp_pos _
  have hP : IsProbabilityMeasure P := isProbabilityMeasure_noiseLaw hθ hρ
  have hQ : IsProbabilityMeasure (ancestralGapLaw p) := isProbabilityMeasure_ancestralGapLaw hp0
  -- The ancestral gaps.
  have hAeq (i : ℕ) : A i = fun ω => gapOf (survival T ω) i :=
    funext fun ω => ancestralGap_eq T ω i
  have hAm (i : ℕ) : Measurable (A i) :=
    hAeq i ▸ (measurable_pi_apply i).comp (measurable_gapOf.comp (measurable_survival T))
  have hAlaw : HasLaw (fun ω i => A i ω) (Measure.infinitePi fun _ : ℕ => ancestralGapLaw p) P := by
    simp only [hAeq]
    exact hasLaw_gapOf_survival hθ hρ hT hp
  have hA1 (i : ℕ) : HasLaw (A i) (ancestralGapLaw p) P :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ => ancestralGapLaw p) i).hasLaw.comp hAlaw
  have hAind : iIndepFun A P :=
    (iIndepFun_iff_hasLaw_Pi_infinitePi hA1 hAlaw.aemeasurable).2 hAlaw
  have hfst (i : ℕ) : HasLaw (fun ω => (A i ω).1) (geometricMeasure p) P :=
    HasLaw.comp ⟨measurable_fst.aemeasurable, map_fst_ancestralGapLaw hp0⟩ (hA1 i)
  have hsnd (i : ℕ) : HasLaw (fun ω => (A i ω).2) (geometricMeasure p) P :=
    HasLaw.comp ⟨measurable_snd.aemeasurable, map_snd_ancestralGapLaw hp0⟩ (hA1 i)
  -- Almost sure properties of the noise.
  have hae1 : ∀ᵐ ω ∂P, ∀ k : Fin 2 × ℕ, 0 < ω.2.1 k :=
    ae_all_iff.2 fun k => ae_pos_of_hasLaw hθ (hasLaw_waits hθ hρ k)
  have hae2 : ∀ᵐ ω ∂P, ∀ k : Fin 2 × Fin 2 × ℕ, 0 < ω.2.2 k :=
    ae_all_iff.2 fun k => ae_pos_of_hasLaw hρ (hasLaw_lifetimes hθ hρ k)
  have hw (ℓ : Fin 2) : HasLaw (fun ω : Noise => (inserted ℓ ω).1) (expSeq θ) P := by
    have := isProbabilityMeasure_expSeq hθ
    have := isProbabilityMeasure_expSeq hρ
    exact measurePreserving_fst.hasLaw.comp (hasLaw_inserted hθ hρ ℓ)
  have hae3 : ∀ᵐ ω ∂P, ∀ ℓ : Fin 2,
      Filter.Tendsto (insertionTime ω ℓ) Filter.atTop Filter.atTop := by
    refine ae_all_iff.2 fun ℓ => ?_
    filter_upwards [ae_of_ae_map (hw ℓ).aemeasurable
      ((hw ℓ).map_eq ▸ ae_tendsto_arrivalTime hθ)] with ω hω
    exact hω.comp (Filter.tendsto_add_atTop_nat 1)
  have hae4 : ∀ᵐ ω ∂P, Function.Injective ω.1 := by
    have := isProbabilityMeasure_expMeasure hθ
    have := isProbabilityMeasure_expMeasure hρ
    have h : MeasurePreserving (fun ω : Noise => ω.1) P
        (Measure.infinitePi fun _ : Fin 3 × ℕ => (volume : Measure unitInterval)) :=
      measurePreserving_fst
    exact ae_of_ae_map h.aemeasurable (h.map_eq ▸ ae_injective_infinitePi)
  have hae5 : ∀ᵐ ω ∂P,
      Set.Infinite {k | survivesAncestor ω 0 T k ∧ survivesAncestor ω 1 T k} := by
    have := isProbabilityMeasure_pairLaw hρ T
    have h := hasLaw_survival hθ hρ T
    have h1 : pairLaw ρ T {(true, true)} ≠ 0 := fun h1 => by
      have h2 := pairLaw_real_singleton hρ hT true true
      rw [measureReal_def, h1, ENNReal.toReal_zero] at h2
      exact (mul_pos (Real.exp_pos (-(ρ * T))) (Real.exp_pos (-(ρ * T)))).ne h2
    filter_upwards [ae_of_ae_map h.aemeasurable
      (h.map_eq ▸ ae_infinite_mem (measurableSet_singleton _) h1)] with ω hω
    simpa only [Set.mem_singleton_iff, survival_eq_iff] using hω
  -- The surviving insertions.
  let C' : Fin 2 → Noise → ℕ := fun ℓ ω => kept ⟨T, hT⟩ (inserted ℓ ω)
  have hC'm (ℓ : Fin 2) : Measurable (C' ℓ) := (measurable_kept _).comp (measurable_inserted ℓ)
  have hC : ∀ᵐ ω ∂P, ∀ ℓ, C ℓ ω = C' ℓ ω := by
    filter_upwards [hae1, hae3] with ω h1 h3 ℓ
    exact card_survivingInsertions_eq hT (fun k => h1 (ℓ, k)) (h3 ℓ)
  have hC'law (ℓ : Fin 2) : HasLaw (C' ℓ) (poissonMeasure ν) P := by
    simp only [ν, hp, neg_mul]
    exact (hasLaw_kept hθ hρ ⟨T, hT⟩).comp (hasLaw_inserted hθ hρ ℓ)
  have hC'ind : iIndepFun C' P :=
    (iIndepFun_inserted hθ hρ).comp (fun _ => kept ⟨T, hT⟩) fun _ => measurable_kept _
  have hC'A : IndepFun (fun ω ℓ => C' ℓ ω) (fun ω i => A i ω) P := by
    have hk : Measurable fun (v : Fin 2 → (ℕ → ℝ) × (ℕ → ℝ)) ℓ => kept ⟨T, hT⟩ (v ℓ) :=
      Measurable.of_eval fun ℓ => (measurable_kept _).comp (measurable_pi_apply ℓ)
    simp only [hAeq]
    exact (indepFun_inserted_survival hθ hρ T).comp hk measurable_gapOf
  -- The increments of the shared positions.
  have hpos : ∀ᵐ ω ∂P, (V ω 1 = C' 0 ω + (A 0 ω).1 + 1 ∧ W ω 1 = C' 1 ω + (A 0 ω).2 + 1) ∧
      ∀ i, V ω (i + 2) = V ω (i + 1) + (A (i + 1) ω).1 + 1 ∧
        W ω (i + 2) = W ω (i + 1) + (A (i + 1) ω).2 + 1 := by
    filter_upwards [hae4, hae5, hC] with ω h4 h5 hC
    rw [← hC 0, ← hC 1]
    exact sharedPositions_eq h4 h5
  have hV0 (ω : Noise) : V ω 0 = 0 := rfl
  have hW0 (ω : Noise) : W ω 0 = 0 := rfl
  have hstep : ∀ᵐ ω ∂P, ∀ i, V ω (i + 2) - V ω (i + 1) = (A (i + 1) ω).1 + 1 ∧
      W ω (i + 2) - W ω (i + 1) = (A (i + 1) ω).2 + 1 := by
    filter_upwards [hpos] with ω h i
    have := h.2 i
    omega
  have hgeo (a : ℕ) : (geometricMeasure p).real {a} = (p : ℝ) * (1 - (p : ℝ)) ^ a := by
    rw [geometricMeasure_real_singleton (fun h => hp0.ne' (by rw [h]; rfl)), mul_comm]
  have hsucc : HasLaw (fun a : ℕ => a + 1) (Measure.map (fun a : ℕ => a + 1) (geometricMeasure p))
      (geometricMeasure p) := hasLaw_map (measurable_of_countable _).aemeasurable
  refine ⟨hP, hQ, ?_, fun ℓ k => ?_, fun ℓ => ?_, hAind, hA1, fun i a b => ?_,
    (iIndepFun_congr fun ℓ => hC.mono fun ω h => h ℓ).2 hC'ind,
    fun ℓ => (hC'law ℓ).congr (hC.mono fun ω h => h ℓ),
    hC'A.congr (hC.mono fun ω h => funext fun ℓ => (h ℓ).symm) (Filter.EventuallyEq.refl _ _),
    ?_, ?_, fun i hi => ?_, fun i => ⟨hfst i, hsnd i, fun a => ⟨?_, ?_⟩⟩, fun i hi => ?_, ?_⟩
  · filter_upwards [hae1, hae2, hae3, hae4, hae5, hpos] with ω h1 h2 h3 h4 h5 h6
    refine ⟨h1, h2, h3, h4, h5, strictMono_nat_of_lt_succ fun i => ?_,
      strictMono_nat_of_lt_succ fun i => ?_, rfl, rfl⟩
    · cases i with
      | zero => rw [hV0, zero_add, h6.1.1]; exact Nat.succ_pos _
      | succ i => rw [(h6.2 i).1]; omega
    · cases i with
      | zero => rw [hW0, zero_add, h6.1.2]; exact Nat.succ_pos _
      | succ i => rw [(h6.2 i).2]; omega
  · rw [hp, neg_mul, ← expMeasure_real_Ioi_of_nonneg hρ hT]
    exact (hasLaw_lifetimes hθ hρ (ℓ, 0, k)).measureReal_eq (p := (T < ·)) measurableSet_Ioi
  · rw [Real.toNNReal_mul hθ.le, Real.toNNReal_of_nonneg hθ.le, Real.toNNReal_of_nonneg hT]
    refine ((PoissonProcess.hasLaw_count (r := ⟨θ, hθ.le⟩) hθ (hasLaw_wait hθ)
      (iIndepFun_wait hθ) ⟨T, hT⟩).comp (hw ℓ)).congr ?_
    filter_upwards [hae1, hae3] with ω h1 h3
    exact birthCount_eq hT (fun k => h1 (ℓ, k)) (h3 ℓ)
  · refine ((hA1 i).measureReal_eq (p := (· = (a, b))) (measurableSet_singleton _)).trans ?_
    change (ancestralGapLaw p {(a, b)}).toReal = _
    rw [ancestralGapLaw_singleton, ENNReal.toReal_ofReal (gapMass_nonneg hp0.le p.2.2 a b)]
    rfl
  · refine (iIndepFun_congr fun i => ?_).2 (iIndepFun_increments (P := P)
      (Z := fun ω => (C' 0 ω, C' 1 ω)) ((hC'm 0).prodMk (hC'm 1)) hAm
      (hC'A.comp (φ := fun v => (v 0, v 1)) (ψ := id)
        ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1)) measurable_id) hAind)
    filter_upwards [hpos, hstep] with ω h1 h2
    cases i with
    | zero => simp [hV0, hW0, h1.1, Prod.ext_iff]
    | succ i => simp [h2 i, Prod.ext_iff]
  · have h : Measurable fun ω => (C' 0 ω + (A 0 ω).1, C' 1 ω + (A 0 ω).2) :=
      ((hC'm 0).add (measurable_fst.comp (hAm 0))).prodMk
        ((hC'm 1).add (measurable_snd.comp (hAm 0)))
    refine (IdentDistrib.of_ae_eq h.aemeasurable ?_).symm.trans
      (IdentDistrib.of_ae_eq h.aemeasurable ?_)
    · filter_upwards [hpos] with ω h
      simp [h.1]
    · filter_upwards [hC] with ω hC
      simp [hC]
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
    refine (IdentDistrib.of_ae_eq (hAm _).aemeasurable ?_).symm
    filter_upwards [hstep] with ω h
    simp [show j + 2 - 1 = j + 1 by omega, h j]
  · rw [← hgeo a]
    exact (hfst i).measureReal_eq (p := (· = a)) (measurableSet_singleton a)
  · rw [← hgeo a]
    exact (hsnd i).measureReal_eq (p := (· = a)) (measurableSet_singleton a)
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
    have h1 : (fun ω => V ω (j + 2) - V ω (j + 2 - 1)) =ᵐ[P] fun ω => (A (j + 1) ω).1 + 1 :=
      hstep.mono fun ω h => (h j).1
    have h2 : (fun ω => W ω (j + 2) - W ω (j + 2 - 1)) =ᵐ[P] fun ω => (A (j + 1) ω).2 + 1 :=
      hstep.mono fun ω h => (h j).2
    refine ⟨(hsucc.comp (hfst (j + 1))).congr h1, (hsucc.comp (hsnd (j + 1))).congr h2,
      fun a => ⟨?_, ?_⟩⟩
    · rw [← hgeo a]
      refine (measureReal_congr ?_).trans
        ((hfst (j + 1)).measureReal_eq (p := (· = a)) (measurableSet_singleton a))
      filter_upwards [h1] with ω h
      rw [h, Nat.add_right_cancel_iff]
    · rw [← hgeo a]
      refine (measureReal_congr ?_).trans
        ((hsnd (j + 1)).measureReal_eq (p := (· = a)) (measurableSet_singleton a))
      filter_upwards [h2] with ω h
      rw [h, Nat.add_right_cancel_iff]
  · have h1 : MeasurePreserving (tl (α := ℕ × ℕ))
        (Measure.infinitePi fun _ : ℕ => ancestralGapLaw p)
        (Measure.infinitePi fun _ : ℕ => ancestralGapLaw p) :=
      ⟨measurable_tl, Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => ancestralGapLaw p)
        (f := fun k => k + 1) (add_left_injective 1)⟩
    have h2 : MeasurePreserving (fun (x : ℕ → ℕ × ℕ) i => ((x i).1 + 1, (x i).2 + 1))
        (Measure.infinitePi fun _ : ℕ => ancestralGapLaw p)
        (Measure.infinitePi fun _ : ℕ => Measure.map (fun x : ℕ × ℕ => (x.1 + 1, x.2 + 1))
          (ancestralGapLaw p)) :=
      ⟨Measurable.of_eval fun i => (measurable_of_countable fun x : ℕ × ℕ =>
          (x.1 + 1, x.2 + 1)).comp (measurable_pi_apply i),
        Measure.infinitePi_map_pi (fun _ : ℕ => ancestralGapLaw p)
          (f := fun _ x => (x.1 + 1, x.2 + 1)) fun _ => measurable_of_countable _⟩
    refine ((h2.comp h1).hasLaw.comp hAlaw).congr ?_
    filter_upwards [hstep] with ω h
    funext i
    simp [h i, tl]

end WantedExt.Biology.SharedSpacerGapsWanted

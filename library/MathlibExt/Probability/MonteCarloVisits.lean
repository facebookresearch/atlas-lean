/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.StrongLaw
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Data.Nat.Choose.Cast

/-!
# First-visit and every-visit Monte Carlo evaluation of one state

Monte Carlo evaluation estimates the value of a state `s` of an undiscounted episodic process by
averaging the returns observed after visits to `s`. Seen from `s`, an episode visits `s` a random
number `k ≥ 1` of times: each return to `s` earns a loop reward and leaving `s` for the last time
earns an exit reward. Here `k` is geometric, `P(k = i + 1) = p ^ i (1 - p)` with `0 ≤ p < 1`, the
loop rewards have mean `ρ` and the exit reward has mean `τ`, so that the value of `s` is
`V = ρ p / (1 - p) + τ`. Counting visits from `0`, the return after visit `i` is the sum of the
loop rewards of the returns `i + 1, …, k - 1` and of the exit reward.

Assume `n ≥ 1` independent and identically distributed episodes, each potential loop reward and
exit reward independent of its visit count, with the weighted absolute summability of the
convergence theorem. From `n` episodes, the first-visit estimate averages the returns after the
first visits, and the every-visit estimate averages the returns after all visits. The first is
unbiased; the second has expectation `V - ρ p / ((n + 1)(1 - p))`. Both converge almost surely to
`V` when the episodes are independent and identically distributed.

## Main statements

* `integral_firstVisit_everyVisit`: the expectations of the two estimates.
* `tendsto_firstVisit_everyVisit`: both estimates converge almost surely.

## Implementation notes

The expectation of the every-visit estimate reduces to `E[C(k_j, 2) / K]`, where `K` is the total
number of visits. It is computed with `1 / K = ∫ t in 0..1, t ^ (K - 1)`, independence, and the
generating function `E[t ^ k] = (1 - p) t / (1 - p t)`.

## References

* S. P. Singh and R. S. Sutton, *Reinforcement Learning with Replacing Eligibility Traces*,
  Machine Learning 22, 123–158, 1996 (read in the copy on the second author's web page:
  Sections 2.4 and 3 and Appendices A.2–A.4).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped ENNReal

namespace MathlibExt.Probability.MonteCarloVisits

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℝ}

-- The mass of the value `i + 1` of a random number of visits, as an extended real.
private lemma measure_preimage_succ [IsFiniteMeasure P] {k : Ω → ℕ}
    (hlaw : ∀ i, P.real (k ⁻¹' {i + 1}) = p ^ i * (1 - p)) (i : ℕ) :
    P (k ⁻¹' {i + 1}) = ENNReal.ofReal (p ^ i * (1 - p)) := by
  rw [← hlaw i, ofReal_measureReal]

-- The expectation of a nonnegative function of a natural random variable, as a series.
private lemma lintegral_comp_eq_tsum {k : Ω → ℕ} (hk : Measurable k)
    (h : ℕ → ℝ≥0∞) : ∫⁻ ω, h (k ω) ∂P = ∑' a, h a * P (k ⁻¹' {a}) := by
  rw [← lintegral_map (measurable_of_countable h) hk, lintegral_countable']
  congr 1 with a
  rw [Measure.map_apply hk (measurableSet_singleton a)]

-- A geometric number of visits is positive almost surely.
private lemma measure_preimage_zero [IsProbabilityMeasure P] (hp0 : 0 ≤ p) (hp1 : p < 1)
    {k : Ω → ℕ} (hk : Measurable k) (hlaw : ∀ i, P.real (k ⁻¹' {i + 1}) = p ^ i * (1 - p)) :
    P (k ⁻¹' {0}) = 0 := by
  have h := lintegral_comp_eq_tsum (P := P) hk (fun _ => 1)
  simp only [lintegral_const, measure_univ, one_mul] at h
  rw [tsum_eq_zero_add' CompleteLattice.summable] at h
  have hs : ∑' i : ℕ, P (k ⁻¹' {i + 1}) = 1 := by
    simp_rw [measure_preimage_succ hlaw]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => mul_nonneg (pow_nonneg hp0 i) (by linarith))
      ((summable_geometric_of_lt_one hp0 hp1).mul_right _), tsum_mul_right,
      tsum_geometric_of_lt_one hp0 hp1, inv_mul_cancel₀ (by linarith), ENNReal.ofReal_one]
  rw [hs] at h
  by_contra hne
  have := ENNReal.lt_add_right ENNReal.one_ne_top hne
  rw [add_comm, ← h] at this
  exact lt_irrefl _ this

-- The expectation of a nonnegative real function of a geometric number of visits.
private lemma integral_comp_eq_tsum [IsProbabilityMeasure P] (hp0 : 0 ≤ p) (hp1 : p < 1)
    {k : Ω → ℕ} (hk : Measurable k) (hlaw : ∀ i, P.real (k ⁻¹' {i + 1}) = p ^ i * (1 - p))
    {g : ℕ → ℝ} (hg : ∀ a, 0 ≤ g a) (hs : Summable fun i => p ^ i * (1 - p) * g (i + 1)) :
    Integrable (fun ω => g (k ω)) P ∧
      ∫ ω, g (k ω) ∂P = ∑' i, p ^ i * (1 - p) * g (i + 1) := by
  have hw : ∀ i : ℕ, 0 ≤ p ^ i * (1 - p) * g (i + 1) := fun i =>
    mul_nonneg (mul_nonneg (pow_nonneg hp0 i) (by linarith)) (hg _)
  have hl : ∫⁻ ω, ENNReal.ofReal (g (k ω)) ∂P =
      ENNReal.ofReal (∑' i, p ^ i * (1 - p) * g (i + 1)) := by
    rw [lintegral_comp_eq_tsum hk (fun a => ENNReal.ofReal (g a)),
      tsum_eq_zero_add' CompleteLattice.summable, measure_preimage_zero hp0 hp1 hk hlaw, mul_zero,
      zero_add, ENNReal.ofReal_tsum_of_nonneg hw hs]
    congr 1 with i
    rw [measure_preimage_succ hlaw, ← ENNReal.ofReal_mul (hg _), mul_comm]
  have hm : AEStronglyMeasurable (fun ω => g (k ω)) P :=
    ((measurable_of_countable g).comp hk).aestronglyMeasurable
  refine ⟨⟨hm, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω => hg _), hl]
    exact ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => hg _) hm, hl,
      ENNReal.toReal_ofReal (tsum_nonneg hw)]

-- The probability that a geometric number of visits exceeds `m`.
private lemma integral_ite_lt [IsProbabilityMeasure P] (hp0 : 0 ≤ p) (hp1 : p < 1)
    {k : Ω → ℕ} (hk : Measurable k) (hlaw : ∀ i, P.real (k ⁻¹' {i + 1}) = p ^ i * (1 - p))
    (m : ℕ) :
    Integrable (fun ω => if m < k ω then (1 : ℝ) else 0) P ∧
      ∫ ω, (if m < k ω then (1 : ℝ) else 0) ∂P = p ^ m := by
  have hsum : HasSum (fun i : ℕ => p ^ i * (1 - p) * (if m < i + 1 then (1 : ℝ) else 0))
      (p ^ m) := by
    refine (hasSum_nat_add_iff' m).1 ?_
    have h0 : ∑ i ∈ range m, p ^ i * (1 - p) * (if m < i + 1 then (1 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun i hi => by
        rw [Finset.mem_range] at hi
        simp [show ¬ m < i + 1 by omega]
    rw [h0, sub_zero]
    have hg := (hasSum_geometric_of_lt_one hp0 hp1).mul_left (p ^ m * (1 - p))
    rw [mul_assoc, mul_inv_cancel₀ (by linarith : (1 - p) ≠ 0), mul_one] at hg
    convert hg using 1
    funext i
    simp only [show m < i + m + 1 by omega, ite_true, mul_one, pow_add]
    ring
  have h := integral_comp_eq_tsum (P := P) hp0 hp1 hk hlaw (g := fun a => if m < a then 1 else 0)
    (fun a => by split_ifs <;> norm_num) hsum.summable
  exact ⟨h.1, h.2.trans hsum.tsum_eq⟩

-- The two series of the generating-function computation.
private lemma hasSum_choose_succ {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    HasSum (fun i : ℕ => ((i + 1).choose 2 : ℝ) * x ^ i) (x / (1 - x) ^ 3) := by
  refine (hasSum_nat_add_iff' 1).1 ?_
  have h2 := (hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) 2
    (by rw [Real.norm_of_nonneg hx0]; exact hx1)).mul_left x
  simp only [Finset.range_one, Finset.sum_singleton]
  rw [Nat.choose_eq_zero_of_lt (by norm_num : 0 + 1 < 2), Nat.cast_zero, zero_mul, sub_zero]
  convert h2 using 1
  · funext i
    rw [show i + 1 + 1 = i + 2 by ring, pow_succ]
    ring
  · ring

-- Pointwise: one over a positive integer `N` is the integral of `t ^ (N - 1)` over `(0, 1]`.
private lemma choose_div_eq_integral (a N : ℕ) (haN : a ≤ N) :
    (a.choose 2 : ℝ) / N = ∫ t in Set.Ioc (0 : ℝ) 1, (a.choose 2 : ℝ) * t ^ (N - 1) := by
  rw [integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one, integral_pow]
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    have : a = 0 := by omega
    simp [this]
  · have : ((N - 1 : ℕ) : ℝ) + 1 = N := by
      rw [Nat.cast_sub hN]; push_cast; ring
    rw [Nat.sub_add_cancel hN, this]
    simp [div_eq_mul_inv, zero_pow hN.ne']

variable [IsProbabilityMeasure P] in
-- The expectation of `C(k_j, 2) t ^ (K - 1)` for `0 ≤ t ≤ 1`, by independence.
private lemma integral_choose_mul_pow {n : ℕ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    {k : Fin (n + 1) → Ω → ℕ} (hk : ∀ j, Measurable (k j)) (hind : iIndepFun k P)
    (hlaw : ∀ j i, P.real (k j ⁻¹' {i + 1}) = p ^ i * (1 - p)) (j : Fin (n + 1)) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∫ ω, ((k j ω).choose 2 : ℝ) * t ^ (∑ i, k i ω - 1) ∂P =
      (1 - p) * p * t / (1 - p * t) ^ 3 * ((1 - p) * t / (1 - p * t)) ^ n := by
  have hpt0 : 0 ≤ p * t := mul_nonneg hp0 ht0
  have hpt1 : p * t < 1 := lt_of_le_of_lt (mul_le_of_le_one_right hp0 ht1) hp1
  set f : Fin (n + 1) → ℕ → ℝ := fun i a => if i = j then (a.choose 2 : ℝ) * t ^ (a - 1)
    else t ^ a with hf
  have hpoint : ∀ ω, ((k j ω).choose 2 : ℝ) * t ^ (∑ i, k i ω - 1) = ∏ i, f i (k i ω) := by
    intro ω
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    have he : ∏ i ∈ univ.erase j, f i (k i ω) = t ^ (∑ i ∈ univ.erase j, k i ω) := by
      rw [← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_congr rfl fun i hi => by simp [hf, Finset.ne_of_mem_erase hi]
    rw [he, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    simp only [hf, ite_true]
    rcases Nat.eq_zero_or_pos (k j ω) with h0 | h0
    · simp [h0]
    · rw [mul_assoc, ← pow_add]
      congr 2
      omega
  simp_rw [hpoint]
  rw [hind.integral_fun_prod_comp (fun i => (hk i).aemeasurable)
    (fun i => (measurable_of_countable _).aestronglyMeasurable),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  have hj : ∫ ω, f j (k j ω) ∂P = (1 - p) * p * t / (1 - p * t) ^ 3 := by
    have hs := (hasSum_choose_succ hpt0 hpt1).mul_left (1 - p)
    have h := integral_comp_eq_tsum (P := P) hp0 hp1 (hk j) (hlaw j)
      (g := fun a => (a.choose 2 : ℝ) * t ^ (a - 1))
      (fun a => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ht0 _)) (by
        convert hs.summable using 1
        funext i
        simp only [Nat.add_sub_cancel, mul_pow]
        ring)
    simp only [hf, ite_true]
    rw [h.2]
    convert hs.tsum_eq using 1
    · congr 1 with i
      simp only [Nat.add_sub_cancel, mul_pow]
      ring
    · ring
  have hi : ∀ i ∈ univ.erase j, ∫ ω, f i (k i ω) ∂P = (1 - p) * t / (1 - p * t) := by
    intro i hi
    have hs := (hasSum_geometric_of_lt_one hpt0 hpt1).mul_left ((1 - p) * t)
    have h := integral_comp_eq_tsum (P := P) hp0 hp1 (hk i) (hlaw i) (g := fun a => t ^ a)
      (fun a => pow_nonneg ht0 _) (by
        convert hs.summable using 1
        funext i
        rw [mul_pow, pow_succ]
        ring)
    simp only [hf, Finset.ne_of_mem_erase hi, ite_false]
    rw [h.2]
    convert hs.tsum_eq using 1
    · congr 1 with i
      rw [mul_pow, pow_succ]
      ring
    · ring
  rw [hj, Finset.prod_congr rfl hi, Finset.prod_const, Finset.card_erase_of_mem (mem_univ j),
    Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel]

-- The integral over `[0, 1]` of the expectation found above.
private lemma integral_generating {n : ℕ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    ∫ t in (0 : ℝ)..1, (1 - p) * p * t / (1 - p * t) ^ 3 * ((1 - p) * t / (1 - p * t)) ^ n =
      p / ((n + 2) * (1 - p)) := by
  have hne : ∀ x ∈ Set.uIcc (0 : ℝ) 1, 1 - p * x ≠ 0 := by
    intro x hx
    rw [Set.uIcc_of_le zero_le_one] at hx
    have : p * x ≤ p := mul_le_of_le_one_right hp0 hx.2
    linarith
  set F : ℝ → ℝ := fun t => (1 - p) ^ (n + 1) * p / (n + 2) * (t / (1 - p * t)) ^ (n + 2)
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F
      ((1 - p) * p * x / (1 - p * x) ^ 3 * ((1 - p) * x / (1 - p * x)) ^ n) x := by
    intro x hx
    have h1 : HasDerivAt (fun t => 1 - p * t) (-p) x := by
      simpa using ((hasDerivAt_id x).const_mul p).const_sub 1
    have h2 := ((hasDerivAt_id x).div h1 (hne x hx)).pow (n + 2)
    have h3 : HasDerivAt F ((1 - p) ^ (n + 1) * p / (n + 2) * (((n + 2 : ℕ) : ℝ) *
        (x / (1 - p * x)) ^ (n + 2 - 1) * ((1 * (1 - p * x) - x * -p) / (1 - p * x) ^ 2))) x :=
      h2.const_mul _
    convert h3 using 1
    have := hne x hx
    rw [show n + 2 - 1 = n + 1 by omega, div_pow, div_pow, mul_pow]
    push_cast
    field_simp
    ring
  have hcont : ContinuousOn
      (fun t => (1 - p) * p * t / (1 - p * t) ^ 3 * ((1 - p) * t / (1 - p * t)) ^ n)
      (Set.uIcc 0 1) := by
    apply ContinuousOn.mul
    · exact ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx => pow_ne_zero _ (hne x hx)
    · exact (ContinuousOn.div (by fun_prop) (by fun_prop) hne).pow n
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  have h1p : (1 - p) ≠ 0 := by linarith
  simp only [F]
  rw [show (1 : ℝ) - p * 1 = 1 - p by ring, show (0 : ℝ) / (1 - p * 0) = 0 by simp,
    zero_pow (by omega : n + 2 ≠ 0), mul_zero, sub_zero, div_pow, one_pow, pow_succ (1 - p) (n + 1)]
  field_simp

variable [IsProbabilityMeasure P] in
-- The key expectation: `E[C(k_j, 2) / K] = p / ((n + 1)(1 - p))` for `n` episodes.
private lemma integral_choose_div_sum {n : ℕ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    {k : Fin (n + 1) → Ω → ℕ} (hk : ∀ j, Measurable (k j)) (hind : iIndepFun k P)
    (hlaw : ∀ j i, P.real (k j ⁻¹' {i + 1}) = p ^ i * (1 - p)) (j : Fin (n + 1)) :
    ∫ ω, ((k j ω).choose 2 : ℝ) / ∑ i, (k i ω : ℝ) ∂P = p / ((n + 2) * (1 - p)) := by
  set ν := volume.restrict (Set.Ioc (0 : ℝ) 1)
  have : IsFiniteMeasure ν := isFiniteMeasure_restrict.2 (by simp)
  have hpt : ∀ ω, ((k j ω).choose 2 : ℝ) / ∑ i, (k i ω : ℝ) =
      ∫ t, ((k j ω).choose 2 : ℝ) * t ^ (∑ i, k i ω - 1) ∂ν := by
    intro ω
    rw [← choose_div_eq_integral _ _
      (Finset.single_le_sum (fun i _ => Nat.zero_le (k i ω)) (mem_univ j))]
    push_cast
    rfl
  have hg := integral_comp_eq_tsum (P := P) hp0 hp1 (hk j) (hlaw j)
    (g := fun a => (a.choose 2 : ℝ)) (fun a => Nat.cast_nonneg _) (by
      convert ((hasSum_choose_succ hp0 hp1).mul_left (1 - p)).summable using 1
      funext i
      ring)
  have hKm : Measurable fun ω => ∑ i, k i ω - 1 :=
    (measurable_of_countable (fun a : ℕ => a - 1)).comp
      (Finset.measurable_sum _ fun i _ => hk i)
  have hint : Integrable (Function.uncurry fun ω (t : ℝ) =>
      ((k j ω).choose 2 : ℝ) * t ^ (∑ i, k i ω - 1)) (P.prod ν) := by
    refine Integrable.mono' (hg.1.comp_fst ν) ?_ ?_
    · exact (((measurable_of_countable (fun a : ℕ => (a.choose 2 : ℝ))).comp
        ((hk j).comp measurable_fst)).mul
        (measurable_snd.pow (hKm.comp measurable_fst))).aestronglyMeasurable
    · filter_upwards [Measure.quasiMeasurePreserving_snd.ae
        (ae_restrict_mem (μ := volume) measurableSet_Ioc)] with z hz
      simp only [Function.uncurry, norm_mul, norm_pow, Real.norm_eq_abs, abs_of_pos hz.1,
        Nat.abs_cast]
      exact mul_le_of_le_one_right (Nat.cast_nonneg _) (pow_le_one₀ hz.1.le hz.2)
  simp_rw [hpt]
  rw [integral_integral_swap hint, setIntegral_congr_fun measurableSet_Ioc
    (fun t ht => integral_choose_mul_pow hp0 hp1 hk hind hlaw j ht.1.le ht.2),
    ← intervalIntegral.integral_of_le zero_le_one, integral_generating hp0 hp1]

-- A series of integrable functions with summable integrated norms and, at each point, finitely
-- many nonzero terms is integrable.
private lemma integrable_tsum_of_finite {F : ℕ → Ω → ℝ} (hF : ∀ i, Integrable (F i) P)
    (hs : Summable fun i => ∫ ω, ‖F i ω‖ ∂P) (N : Ω → ℕ) (hN : ∀ ω i, N ω ≤ i → F i ω = 0) :
    Integrable (fun ω => ∑' i, F i ω) P := by
  have hsum : ∀ ω, HasSum (fun i => F i ω) (∑ i ∈ range (N ω), F i ω) := fun ω =>
    hasSum_sum_of_ne_finset_zero fun i hi => hN ω i (by simpa using hi)
  refine ⟨aestronglyMeasurable_of_tendsto_ae atTop
    (fun m => Finset.aestronglyMeasurable_fun_sum (range m) fun i _ => (hF i).1)
    (ae_of_all _ fun ω => ?_), hasFiniteIntegral_iff_eNorm.mpr ?_⟩
  · rw [(hsum ω).tsum_eq]
    exact (hsum ω).tendsto_sum_nat
  · calc ∫⁻ ω, ‖∑' i, F i ω‖ₑ ∂P ≤ ∫⁻ ω, ∑' i, ‖F i ω‖ₑ ∂P :=
          lintegral_mono fun ω => eNorm_tsum_le_tsum_eNorm
      _ = ∑' i, ∫⁻ ω, ‖F i ω‖ₑ ∂P := lintegral_tsum fun i => (hF i).1.aemeasurable.eNorm
      _ = ∑' i, ENNReal.ofReal (∫ ω, ‖F i ω‖ ∂P) := by
          congr 1 with i
          rw [ofReal_integral_norm_eq_lintegral_eNorm (hF i)]
      _ = ENNReal.ofReal (∑' i, ∫ ω, ‖F i ω‖ ∂P) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun i => integral_nonneg fun _ => norm_nonneg _) hs).symm
      _ < ⊤ := ENNReal.ofReal_lt_top

variable [IsProbabilityMeasure P] in
-- The loop rewards of one episode, weighted by functions of the numbers of visits.
private lemma integral_tsum_mul {n : ℕ} (hp0 : 0 ≤ p) (hp1 : p < 1) {k : Fin n → Ω → ℕ}
    (hk : ∀ j, Measurable (k j)) (hlaw : ∀ j i, P.real (k j ⁻¹' {i + 1}) = p ^ i * (1 - p))
    {R : ℕ → Ω → ℝ} {ρ : ℝ} (hR : ∀ m, Integrable (R m) P) (hRmean : ∀ m, ∫ ω, R m ω ∂P = ρ)
    {B : ℕ → ℝ} (hB0 : ∀ m, 0 ≤ B m) (hB : Summable fun m => B m * p ^ m)
    (hRsum : Summable fun m => B m * p ^ m * ∫ ω, |R m ω| ∂P)
    (hRind : ∀ m, IndepFun (R m) (fun ω i => k i ω) P) (j : Fin n)
    (ψ : ℕ → (Fin n → ℕ) → ℝ) (hψ0 : ∀ m c, 0 ≤ ψ m c)
    (hψ1 : ∀ m c, ψ m c ≤ if m + 1 < c j then B m else 0) :
    Integrable (fun ω => ∑' m, R m ω * ψ m (fun i => k i ω)) P ∧
      Summable (fun m => ∫ ω, ψ m (fun i => k i ω) ∂P) ∧
      ∫ ω, ∑' m, R m ω * ψ m (fun i => k i ω) ∂P =
        ρ * ∑' m, ∫ ω, ψ m (fun i => k i ω) ∂P := by
  set κ : Ω → Fin n → ℕ := fun ω i => k i ω with hκ
  have hκm : Measurable κ := Measurable.of_eval hk
  have hψm : ∀ m, Measurable (ψ m) := fun m => measurable_of_countable _
  have hψ1' : ∀ m c, ψ m c ≤ B m := fun m c => (hψ1 m c).trans (by split_ifs <;> simp [hB0 m])
  have hψi : ∀ m, Integrable (fun ω => ψ m (κ ω)) P := fun m =>
    Integrable.mono' (integrable_const (B m)) ((hψm m).comp hκm).aestronglyMeasurable
      (ae_of_all _ fun ω => by rw [Real.norm_of_nonneg (hψ0 m (κ ω))]; exact hψ1' m _)
  have hψle : ∀ m, ∫ ω, ψ m (κ ω) ∂P ≤ B m * p ^ (m + 1) := fun m => by
    have h := integral_ite_lt hp0 hp1 (hk j) (hlaw j) (m + 1)
    rw [← h.2, ← integral_const_mul]
    refine integral_mono (hψi m) (h.1.const_mul (B m)) fun ω => ?_
    have := hψ1 m (κ ω)
    simp only [hκ] at this ⊢
    split_ifs at this ⊢ <;> simpa using this
  have hgeom : Summable fun m : ℕ => B m * p ^ (m + 1) :=
    (hB.mul_left p).congr fun m => by ring
  have hψsum : Summable fun m => ∫ ω, ψ m (κ ω) ∂P :=
    Summable.of_nonneg_of_le (fun m => integral_nonneg fun ω => hψ0 _ _) hψle hgeom
  have hfi : ∀ m, Integrable (fun ω => R m ω * ψ m (κ ω)) P := fun m =>
    Integrable.mono' ((hR m).norm.const_mul (B m))
      ((hR m).1.mul ((hψm m).comp hκm).aestronglyMeasurable)
      (ae_of_all _ fun ω => by
        rw [norm_mul, Real.norm_of_nonneg (hψ0 m (κ ω)), mul_comm]
        exact mul_le_mul_of_nonneg_right (hψ1' m _) (norm_nonneg _))
  have hfmean : ∀ m, ∫ ω, R m ω * ψ m (κ ω) ∂P = ρ * ∫ ω, ψ m (κ ω) ∂P := fun m => by
    rw [← hRmean m]
    exact ((hRind m).comp measurable_id (hψm m)).integral_fun_mul_eq_mul_integral
      (hR m).1 ((hψm m).comp hκm).aestronglyMeasurable
  have hfnorm : ∀ m, ∫ ω, ‖R m ω * ψ m (κ ω)‖ ∂P = (∫ ω, |R m ω| ∂P) * ∫ ω, ψ m (κ ω) ∂P :=
    fun m => by
      simp_rw [norm_mul, Real.norm_of_nonneg (hψ0 _ _)]
      have h := ((hRind m).comp measurable_norm (hψm m)).integral_fun_mul_eq_mul_integral
        (hR m).1.norm ((hψm m).comp hκm).aestronglyMeasurable
      simpa [Function.comp_def, Real.norm_eq_abs] using h
  have hsumnorm : Summable fun m => ∫ ω, ‖R m ω * ψ m (κ ω)‖ ∂P := by
    refine Summable.of_nonneg_of_le (fun m => integral_nonneg fun _ => norm_nonneg _)
      (fun m => ?_) (hRsum.mul_left p)
    rw [hfnorm m]
    calc (∫ ω, |R m ω| ∂P) * ∫ ω, ψ m (κ ω) ∂P ≤ (∫ ω, |R m ω| ∂P) * (B m * p ^ (m + 1)) :=
          mul_le_mul_of_nonneg_left (hψle m) (integral_nonneg fun _ => abs_nonneg _)
      _ = p * (B m * p ^ m * ∫ ω, |R m ω| ∂P) := by ring
  have hzero : ∀ ω m, k j ω ≤ m + 1 → R m ω * ψ m (κ ω) = 0 := fun ω m hm => by
    have h1 := hψ1 m (κ ω)
    simp only [hκ, show ¬ m + 1 < k j ω by omega, ite_false] at h1
    rw [le_antisymm h1 (hψ0 _ _), mul_zero]
  have hint := integrable_tsum_of_finite hfi hsumnorm (fun ω => k j ω)
    (fun ω m hm => hzero ω m (by omega))
  refine ⟨hint, hψsum, ?_⟩
  have h1 := hasSum_integral_of_summable_integral_norm hfi hsumnorm
  simp_rw [hfmean] at h1
  exact h1.unique (hψsum.hasSum.mul_left ρ)

-- Summed over the visits of an episode, the return after visit `i` counts the loop reward
-- `r m` once for each of the visits `0, …, m`.
private lemma sum_returns (N : ℕ) (r : ℕ → ℝ) (c : ℝ) :
    ∑ i ∈ range N, (∑ m ∈ Ico i (N - 1), r m + c) =
      ∑ m ∈ range (N - 1), ((m : ℝ) + 1) * r m + N * c := by
  rw [Finset.sum_add_distrib, Finset.sum_const, card_range, nsmul_eq_mul]
  congr 1
  rw [Finset.sum_comm' (t' := range (N - 1)) (s' := fun m => range (m + 1))]
  · refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_const, card_range, nsmul_eq_mul]
    push_cast
    ring
  · intro i m
    simp only [mem_range, mem_Ico]
    omega

-- `1 + 2 + ⋯ + (N - 1) = C(N, 2)`.
private lemma sum_range_cast_succ (N : ℕ) :
    ∑ m ∈ range (N - 1), ((m : ℝ) + 1) = (N.choose 2 : ℝ) := by
  rw [Nat.cast_choose_two]
  rcases N with _ | N
  · simp
  · simp only [Nat.add_sub_cancel]
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring

variable [IsProbabilityMeasure P] in
-- The mean of a geometric number of visits is `1 / (1 - p)`.
private lemma integral_cast (hp0 : 0 ≤ p) (hp1 : p < 1) {k : Ω → ℕ} (hk : Measurable k)
    (hlaw : ∀ i, P.real (k ⁻¹' {i + 1}) = p ^ i * (1 - p)) :
    Integrable (fun ω => (k ω : ℝ)) P ∧ ∫ ω, (k ω : ℝ) ∂P = 1 / (1 - p) := by
  have hs := (hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) 1
    (by rw [Real.norm_of_nonneg hp0]; exact hp1)).mul_left (1 - p)
  have hs' : HasSum (fun i : ℕ => p ^ i * (1 - p) * ((i + 1 : ℕ) : ℝ)) (1 / (1 - p)) := by
    convert hs using 1
    · funext i
      simp only [Nat.choose_one_right]
      ring
    · have : (1 - p) ≠ 0 := by linarith
      field_simp
  have h := integral_comp_eq_tsum (P := P) hp0 hp1 hk hlaw (g := fun a => (a : ℝ))
    (fun a => Nat.cast_nonneg a) hs'.summable
  exact ⟨h.1, h.2.trans hs'.tsum_eq⟩

-- `∑ (m + 1) p ^ m = 1 / (1 - p) ^ 2`.
private lemma hasSum_succ_mul_pow (hp0 : 0 ≤ p) (hp1 : p < 1) :
    HasSum (fun m : ℕ => ((m : ℝ) + 1) * p ^ m) (1 / (1 - p) ^ 2) := by
  convert hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) 1
    (by rw [Real.norm_of_nonneg hp0]; exact hp1) using 1
  funext m
  simp

variable [IsProbabilityMeasure P] in
-- The first-visit return of one episode has mean `ρ p / (1 - p) + τ`.
private lemma firstReturn_spec (hp0 : 0 ≤ p) (hp1 : p < 1) {k : Ω → ℕ} (hk : Measurable k)
    (hlaw : ∀ i, P.real (k ⁻¹' {i + 1}) = p ^ i * (1 - p)) {R : ℕ → Ω → ℝ} {T : Ω → ℝ}
    {ρ τ : ℝ} (hR : ∀ m, Integrable (R m) P) (hRmean : ∀ m, ∫ ω, R m ω ∂P = ρ)
    (hRsum : Summable fun m => p ^ m * ∫ ω, |R m ω| ∂P) (hRind : ∀ m, IndepFun (R m) k P)
    (hT : Integrable T P) (hTmean : ∫ ω, T ω ∂P = τ) :
    Integrable (fun ω => ∑ m ∈ range (k ω - 1), R m ω + T ω) P ∧
      ∫ ω, (∑ m ∈ range (k ω - 1), R m ω + T ω) ∂P = ρ * p / (1 - p) + τ := by
  have hA := integral_tsum_mul (n := 1) (k := fun _ => k) hp0 hp1 (fun _ => hk)
    (fun _ => hlaw) hR hRmean (B := fun _ => 1) (fun _ => zero_le_one)
    (by simpa using summable_geometric_of_lt_one hp0 hp1) (by simpa using hRsum)
    (fun m => (hRind m).comp measurable_id (measurable_of_countable fun a (_ : Fin 1) => a)) 0
    (fun m c => if m + 1 < c 0 then 1 else 0) (fun m c => by split_ifs <;> norm_num)
    (fun m c => le_rfl)
  have heq : ∀ ω, ∑ m ∈ range (k ω - 1), R m ω =
      ∑' m, R m ω * (if m + 1 < k ω then 1 else 0) := by
    intro ω
    rw [tsum_eq_sum (s := range (k ω - 1)) fun m hm => by
      rw [mem_range] at hm
      simp [show ¬ m + 1 < k ω by omega]]
    exact Finset.sum_congr rfl fun m hm => by
      rw [mem_range] at hm
      simp [show m + 1 < k ω by omega]
  simp_rw [heq]
  refine ⟨hA.1.add hT, ?_⟩
  rw [integral_add hA.1 hT, hA.2.2, hTmean]
  have hi : ∀ m, ∫ ω, (if m + 1 < k ω then (1 : ℝ) else 0) ∂P = p ^ (m + 1) := fun m =>
    (integral_ite_lt hp0 hp1 hk hlaw (m + 1)).2
  have hgeom : ∑' m : ℕ, p ^ (m + 1) = p / (1 - p) := by
    simp_rw [pow_succ']
    rw [tsum_mul_left, tsum_geometric_of_lt_one hp0 hp1, div_eq_mul_inv]
  simp only [hi, hgeom]
  ring

variable [IsProbabilityMeasure P] in
-- The sum of the returns after all visits of one episode has mean
-- `ρ p / (1 - p) ^ 2 + τ / (1 - p)`.
private lemma sumReturns_spec (hp0 : 0 ≤ p) (hp1 : p < 1) {k : Ω → ℕ} (hk : Measurable k)
    (hlaw : ∀ i, P.real (k ⁻¹' {i + 1}) = p ^ i * (1 - p)) {R : ℕ → Ω → ℝ} {T : Ω → ℝ}
    {ρ τ : ℝ} (hR : ∀ m, Integrable (R m) P) (hRmean : ∀ m, ∫ ω, R m ω ∂P = ρ)
    (hRsum : Summable fun m : ℕ => ((m : ℝ) + 1) * p ^ m * ∫ ω, |R m ω| ∂P)
    (hRind : ∀ m, IndepFun (R m) k P) (hT : Integrable T P) (hTmean : ∫ ω, T ω ∂P = τ)
    (hTind : IndepFun T k P) :
    Integrable (fun ω => ∑ i ∈ range (k ω), (∑ m ∈ Ico i (k ω - 1), R m ω + T ω)) P ∧
      ∫ ω, ∑ i ∈ range (k ω), (∑ m ∈ Ico i (k ω - 1), R m ω + T ω) ∂P =
        ρ * p / (1 - p) ^ 2 + τ / (1 - p) := by
  have hA := integral_tsum_mul (n := 1) (k := fun _ => k) hp0 hp1 (fun _ => hk)
    (fun _ => hlaw) hR hRmean (B := fun m : ℕ => (m : ℝ) + 1) (fun _ => by positivity)
    (hasSum_succ_mul_pow hp0 hp1).summable hRsum
    (fun m => (hRind m).comp measurable_id (measurable_of_countable fun a (_ : Fin 1) => a)) 0
    (fun (m : ℕ) c => ((m : ℝ) + 1) * if m + 1 < c 0 then 1 else 0)
    (fun m c => mul_nonneg (by positivity) (by split_ifs <;> norm_num))
    (fun m c => by split_ifs <;> simp)
  have hK := integral_cast hp0 hp1 hk hlaw
  have hKT : IndepFun (fun ω => (k ω : ℝ)) T P :=
    hTind.symm.comp (measurable_of_countable fun a : ℕ => (a : ℝ)) measurable_id
  have heq : ∀ ω, ∑ i ∈ range (k ω), (∑ m ∈ Ico i (k ω - 1), R m ω + T ω) =
      ∑' m, R m ω * (((m : ℝ) + 1) * if m + 1 < k ω then 1 else 0) + (k ω : ℝ) * T ω := by
    intro ω
    rw [sum_returns, tsum_eq_sum (s := range (k ω - 1)) fun m hm => by
      rw [mem_range] at hm
      simp [show ¬ m + 1 < k ω by omega]]
    congr 1
    exact Finset.sum_congr rfl fun m hm => by
      rw [mem_range] at hm
      simp only [show m + 1 < k ω by omega, ite_true, mul_one]
      ring
  simp_rw [heq]
  have hKTi : Integrable (fun ω => (k ω : ℝ) * T ω) P := hKT.integrable_mul hK.1 hT
  refine ⟨hA.1.add hKTi, ?_⟩
  rw [integral_add hA.1 hKTi, hA.2.2, hKT.integral_fun_mul_eq_mul_integral hK.1.1 hT.1, hK.2,
    hTmean]
  have hi : ∀ m : ℕ, ∫ ω, ((m : ℝ) + 1) * (if m + 1 < k ω then (1 : ℝ) else 0) ∂P =
      ((m : ℝ) + 1) * p ^ (m + 1) := fun m => by
    rw [integral_const_mul, (integral_ite_lt hp0 hp1 hk hlaw (m + 1)).2]
  have hs : ∑' m : ℕ, ((m : ℝ) + 1) * p ^ (m + 1) = p / (1 - p) ^ 2 := by
    have := ((hasSum_succ_mul_pow hp0 hp1).mul_left p).tsum_eq
    rw [← mul_div_assoc, mul_one] at this
    rw [← this]
    congr 1 with m
    ring
  simp only [hi, hs]
  ring

/-- **The expectations of first-visit and every-visit Monte Carlo estimates.** On a
probability space, let $n \ge 1$ episodes be observed from one state $s$ of an undiscounted
episodic process, and let $0 \le p < 1$. Episode $j$ visits $s$ a random number $k_j$ of times,
with $P(k_j = i + 1) = p^i (1 - p)$ for every integer $i \ge 0$, and $k_1, \dots, k_n$ are
independent. For $m \ge 0$, the transition from visit $m$ to visit $m + 1$ of episode $j$, when it
happens, earns the loop reward $R_{j,m}$, and leaving $s$ after the last visit earns the exit reward
$T_j$. Each $R_{j,m}$ is integrable with mean $\rho$, each $T_j$ is integrable with mean $\tau$,
each of them is independent of the vector $(k_1, \dots, k_n)$, and $\sum_m p^m \mathbb E|R_{j,m}|$
is finite for every $j$, where $\mathbb E$ denotes expectation (for instance when the
$\mathbb E|R_{j,m}|$ are bounded). Counting visits from $0$, the return after visit $i$ of episode
$j$ is
$$G_{j,i} = \sum_{m=i}^{k_j - 2} R_{j,m} + T_j .$$
Let $V = \rho p / (1 - p) + \tau$, let $F_n = \frac1n \sum_j G_{j,0}$ be the first-visit estimate,
and let $E_n = \sum_j \sum_{i=0}^{k_j - 1} G_{j,i} \big/ \sum_j k_j$ be the every-visit estimate.
Then:

1. $\mathbb E[F_n] = V$;
2. $\mathbb E[E_n] = V - \dfrac{1}{n+1} \cdot \dfrac{\rho p}{1 - p}$.

Source: S. P. Singh and R. S. Sutton, *Reinforcement Learning with Replacing Eligibility
Traces*, Machine Learning 22, 123–158, 1996 (read in the copy on the second author's web page).
Item 1 is their Theorem 6 and item 2 their Theorem 7, for their two-state abstraction of
Section 3.3 with independent rewards. Derived here: the weaker independence hypotheses, rewards of
any sign under the summability condition, and the proof of item 2, which uses the integral of
$t^{K-1}$ over $[0, 1]$, where $K = \sum_j k_j$; theirs (Appendix A.4) counts the compositions of
the total number of revisits. -/
theorem integral_firstVisit_everyVisit {n : ℕ} (hn : 0 < n) (hp0 : 0 ≤ p) (hp1 : p < 1)
    {k : Fin n → Ω → ℕ} {R : Fin n → ℕ → Ω → ℝ} {T : Fin n → Ω → ℝ} {ρ τ : ℝ}
    (hk : ∀ j, Measurable (k j)) (hind : iIndepFun k P)
    (hlaw : ∀ j i, P.real (k j ⁻¹' {i + 1}) = p ^ i * (1 - p))
    (hR : ∀ j m, Integrable (R j m) P) (hRmean : ∀ j m, ∫ ω, R j m ω ∂P = ρ)
    (hRsum : ∀ j, Summable fun m => p ^ m * ∫ ω, |R j m ω| ∂P)
    (hRind : ∀ j m, IndepFun (R j m) (fun ω i => k i ω) P)
    (hT : ∀ j, Integrable (T j) P) (hTmean : ∀ j, ∫ ω, T j ω ∂P = τ)
    (hTind : ∀ j, IndepFun (T j) (fun ω i => k i ω) P) :
    ∫ ω, (∑ j, (∑ m ∈ range (k j ω - 1), R j m ω + T j ω)) / n ∂P = ρ * p / (1 - p) + τ ∧
    ∫ ω, (∑ j, ∑ i ∈ range (k j ω), (∑ m ∈ Ico i (k j ω - 1), R j m ω + T j ω)) /
        ∑ j, (k j ω : ℝ) ∂P = ρ * p / (1 - p) + τ - ρ * p / ((n + 1) * (1 - p)) := by
  have := hind.isProbabilityMeasure
  have h1p : (1 - p) ≠ 0 := by linarith
  have hfirst := fun j => firstReturn_spec hp0 hp1 (hk j) (hlaw j) (hR j) (hRmean j) (hRsum j)
    (fun m => (hRind j m).comp measurable_id (measurable_pi_apply j)) (hT j) (hTmean j)
  refine ⟨?_, ?_⟩
  · rw [integral_div, integral_finsetSum _ fun j _ => (hfirst j).1]
    simp only [(hfirst _).2, Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  -- the every-visit estimate
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have hsum0 : ∀ (c : Fin (n + 1) → ℕ) j, (c j : ℝ) ≤ ∑ i, (c i : ℝ) := fun c j =>
    Finset.single_le_sum (fun i _ => Nat.cast_nonneg (c i)) (mem_univ j)
  have hsumnn : ∀ c : Fin (n + 1) → ℕ, 0 ≤ ∑ i, (c i : ℝ) := fun c =>
    Finset.sum_nonneg fun i _ => Nat.cast_nonneg _
  set ψ : Fin (n + 1) → ℕ → (Fin (n + 1) → ℕ) → ℝ := fun j m c =>
    ((m : ℝ) + 1) * (if m + 1 < c j then 1 else 0) / ∑ i, (c i : ℝ) with hψ
  set χ : Fin (n + 1) → (Fin (n + 1) → ℕ) → ℝ := fun j c => (c j : ℝ) / ∑ i, (c i : ℝ) with hχ
  have hψ0 : ∀ j m c, 0 ≤ ψ j m c := fun j m c =>
    div_nonneg (mul_nonneg (by positivity) (by split_ifs <;> norm_num)) (hsumnn c)
  have hψ1 : ∀ j m c, ψ j m c ≤ if m + 1 < c j then 1 else 0 := by
    intro j m c
    simp only [hψ]
    split_ifs with h
    · refine div_le_one_of_le₀ ?_ (hsumnn c)
      rw [mul_one]
      exact le_trans (by exact_mod_cast h.le) (hsum0 c j)
    · simp
  have hχ0 : ∀ j c, 0 ≤ χ j c := fun j c => div_nonneg (Nat.cast_nonneg _) (hsumnn c)
  have hχ1 : ∀ j c, χ j c ≤ 1 := fun j c => div_le_one_of_le₀ (hsum0 c j) (hsumnn c)
  have hpt : ∀ ω, (∑ j, ∑ i ∈ range (k j ω), (∑ m ∈ Ico i (k j ω - 1), R j m ω + T j ω)) /
      ∑ j, (k j ω : ℝ) = ∑ j, (∑' m, R j m ω * ψ j m (fun i => k i ω)) +
        ∑ j, T j ω * χ j (fun i => k i ω) := by
    intro ω
    simp_rw [sum_returns]
    rw [Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [add_div]
    congr 1
    · rw [tsum_eq_sum (s := range (k j ω - 1)) fun m hm => by
        rw [mem_range] at hm
        simp [hψ, show ¬ m + 1 < k j ω by omega], Finset.sum_div]
      exact Finset.sum_congr rfl fun m hm => by
        rw [mem_range] at hm
        simp only [hψ, show m + 1 < k j ω by omega, ite_true]
        ring
    · simp only [hχ]
      ring
  have hA := fun j => integral_tsum_mul hp0 hp1 hk hlaw (hR j) (hRmean j) (B := fun _ => 1)
    (fun _ => zero_le_one) (by simpa using summable_geometric_of_lt_one hp0 hp1)
    (by simpa using hRsum j) (hRind j) j (ψ j) (hψ0 j) (hψ1 j)
  have hκm : Measurable fun ω (i : Fin (n + 1)) => k i ω := Measurable.of_eval hk
  have hχi : ∀ j, Integrable (fun ω => χ j (fun i => k i ω)) P := fun j =>
    Integrable.mono' (integrable_const (1 : ℝ))
      ((measurable_of_countable (χ j)).comp hκm).aestronglyMeasurable
      (ae_of_all _ fun ω => by
        rw [Real.norm_of_nonneg (hχ0 j (fun i => k i ω))]; exact hχ1 j (fun i => k i ω))
  have hTχi : ∀ j, Integrable (fun ω => T j ω * χ j (fun i => k i ω)) P := fun j =>
    Integrable.mono' (hT j).norm ((hT j).1.mul (hχi j).1)
      (ae_of_all _ fun ω => by
        rw [norm_mul, Real.norm_of_nonneg (hχ0 j (fun i => k i ω))]
        exact mul_le_of_le_one_right (norm_nonneg _) (hχ1 j (fun i => k i ω)))
  have hTχ : ∀ j, ∫ ω, T j ω * χ j (fun i => k i ω) ∂P = τ * ∫ ω, χ j (fun i => k i ω) ∂P :=
    fun j => by
      rw [← hTmean j]
      exact ((hTind j).comp measurable_id
        (measurable_of_countable (χ j))).integral_fun_mul_eq_mul_integral (hT j).1 (hχi j).1
  have hχsum : ∑ j, ∫ ω, χ j (fun i => k i ω) ∂P = 1 := by
    rw [← integral_finsetSum _ fun j _ => hχi j]
    have h0 := measure_preimage_zero hp0 hp1 (hk 0) (hlaw 0)
    rw [measure_eq_zero_iff_ae_notMem] at h0
    rw [integral_congr_ae (g := fun _ => (1 : ℝ)) ?_]
    · simp
    filter_upwards [h0] with ω hω
    have hk0 : k 0 ω ≠ 0 := hω
    have hpos : (0 : ℝ) < ∑ i, (k i ω : ℝ) :=
      lt_of_lt_of_le (by exact_mod_cast Nat.pos_of_ne_zero hk0) (hsum0 (fun i => k i ω) 0)
    simp only [hχ, ← Finset.sum_div]
    exact div_self hpos.ne'
  have hcore : ∀ j, ∑' m, ∫ ω, ψ j m (fun i => k i ω) ∂P = p / ((n + 2) * (1 - p)) := by
    intro j
    have hψi : ∀ m, Integrable (fun ω => ψ j m (fun i => k i ω)) P := fun m =>
      Integrable.mono' (integrable_const (1 : ℝ))
        ((measurable_of_countable (ψ j m)).comp hκm).aestronglyMeasurable
        (ae_of_all _ fun ω => by
          rw [Real.norm_of_nonneg (hψ0 j m (fun i => k i ω))]
          exact (hψ1 j m (fun i => k i ω)).trans (by split_ifs <;> norm_num))
    have hs : Summable fun m => ∫ ω, ‖ψ j m (fun i => k i ω)‖ ∂P := by
      refine (hA j).2.1.congr fun m => integral_congr_ae (ae_of_all _ fun ω => ?_)
      exact (Real.norm_of_nonneg (hψ0 j m (fun i => k i ω))).symm
    rw [(hasSum_integral_of_summable_integral_norm hψi hs).tsum_eq]
    have heq : ∀ ω, ∑' m, ψ j m (fun i => k i ω) =
        ((k j ω).choose 2 : ℝ) / ∑ i, (k i ω : ℝ) := by
      intro ω
      rw [tsum_eq_sum (s := range (k j ω - 1)) fun m hm => by
        rw [mem_range] at hm
        simp [hψ, show ¬ m + 1 < k j ω by omega], ← sum_range_cast_succ, Finset.sum_div]
      exact Finset.sum_congr rfl fun m hm => by
        rw [mem_range] at hm
        simp only [hψ, show m + 1 < k j ω by omega, ite_true, mul_one]
    simp_rw [heq]
    exact integral_choose_div_sum hp0 hp1 hk hind hlaw j
  simp_rw [hpt]
  rw [integral_add (integrable_finsetSum _ fun j _ => (hA j).1)
      (integrable_finsetSum _ fun j _ => hTχi j),
    integral_finsetSum _ fun j _ => (hA j).1, integral_finsetSum _ fun j _ => hTχi j]
  simp only [(hA _).2.2, hcore, hTχ, ← Finset.mul_sum, hχsum, Finset.sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp
  ring

/-- **Both Monte Carlo estimates converge almost surely.** On a probability space, let $0 \le
p < 1$ and consider a sequence of episodes $j = 0, 1, 2, \dots$ observed from one state $s$ of an
undiscounted episodic process. Episode $j$ visits $s$ a random number $k_j$ of times; for
$m \ge 0$, the transition from visit $m$ to visit $m + 1$, when it happens, earns the loop reward
$R_{j,m}$, and leaving $s$ after the last visit earns the exit reward $T_j$. Suppose that the
episodes, as random elements $(k_j, (R_{j,m})_{m \ge 0}, T_j)$, are pairwise independent and
identically distributed; that $P(k_0 = i + 1) = p^i (1 - p)$ for every integer $i \ge 0$; that each
$R_{0,m}$ is integrable with mean $\rho$ and independent of $k_0$, with
$\sum_m (m + 1) p^m \mathbb E|R_{0,m}|$ finite, where $\mathbb E$ denotes expectation; and that
$T_0$ is integrable with mean $\tau$ and independent of $k_0$. Let
$G_{j,i} = \sum_{m=i}^{k_j - 2} R_{j,m} + T_j$ be the return after visit $i$ of episode $j$ (visits
counted from $0$) and $V = \rho p / (1 - p) + \tau$. Then, almost surely, as $N \to \infty$,
$$\frac1N \sum_{j < N} G_{j,0} \to V \qquad\text{and}\qquad
\frac{\sum_{j < N} \sum_{i < k_j} G_{j,i}}{\sum_{j < N} k_j} \to V .$$

Source: derived here, from the strong law of large numbers. S. P. Singh and R. S. Sutton,
*Reinforcement Learning with Replacing Eligibility Traces*, Machine Learning 22, 123–158, 1996
(read in the copy on the second author's web page), list both estimates as convergent (Table 1)
and state in Corollary 7a that the every-visit estimate is unbiased in the limit. -/
theorem tendsto_firstVisit_everyVisit [IsProbabilityMeasure P] (hp0 : 0 ≤ p) (hp1 : p < 1)
    {k : ℕ → Ω → ℕ} {R : ℕ → ℕ → Ω → ℝ} {T : ℕ → Ω → ℝ} {ρ τ : ℝ} (hk : Measurable (k 0))
    (hlaw : ∀ i, P.real (k 0 ⁻¹' {i + 1}) = p ^ i * (1 - p))
    (hR : ∀ m, Integrable (R 0 m) P) (hRmean : ∀ m, ∫ ω, R 0 m ω ∂P = ρ)
    (hRsum : Summable fun m : ℕ => ((m : ℝ) + 1) * p ^ m * ∫ ω, |R 0 m ω| ∂P)
    (hRind : ∀ m, IndepFun (R 0 m) (k 0) P) (hT : Integrable (T 0) P)
    (hTmean : ∫ ω, T 0 ω ∂P = τ) (hTind : IndepFun (T 0) (k 0) P)
    (hindep : Pairwise fun i j => IndepFun (fun ω => (k i ω, (fun m => R i m ω, T i ω)))
      (fun ω => (k j ω, (fun m => R j m ω, T j ω))) P)
    (hident : ∀ j, IdentDistrib (fun ω => (k j ω, (fun m => R j m ω, T j ω)))
      (fun ω => (k 0 ω, (fun m => R 0 m ω, T 0 ω))) P P) :
    ∀ᵐ ω ∂P,
      Tendsto (fun N : ℕ => (∑ j ∈ range N, (∑ m ∈ range (k j ω - 1), R j m ω + T j ω)) / N)
        atTop (𝓝 (ρ * p / (1 - p) + τ)) ∧
      Tendsto (fun N : ℕ => (∑ j ∈ range N, ∑ i ∈ range (k j ω),
          (∑ m ∈ Ico i (k j ω - 1), R j m ω + T j ω)) / ∑ j ∈ range N, (k j ω : ℝ))
        atTop (𝓝 (ρ * p / (1 - p) + τ)) := by
  set e : ℕ → Ω → ℕ × ((ℕ → ℝ) × ℝ) := fun j ω => (k j ω, (fun m => R j m ω, T j ω))
  have hslln : ∀ f : ℕ × ((ℕ → ℝ) × ℝ) → ℝ, Measurable f →
      Integrable (fun ω => f (e 0 ω)) P → ∀ᵐ ω ∂P, Tendsto
        (fun N : ℕ => (N : ℝ)⁻¹ • ∑ j ∈ range N, f (e j ω)) atTop (𝓝 (∫ ω, f (e 0 ω) ∂P)) :=
    fun f hf hint => strong_law_ae (fun j ω => f (e j ω)) hint
      (fun i j hij => (hindep hij).comp hf hf) (fun j => (hident j).comp hf)
  have hmeas : ∀ (g : ℕ → (ℕ → ℝ) → ℝ → ℝ), (∀ a, Measurable fun x : (ℕ → ℝ) × ℝ =>
      g a x.1 x.2) → Measurable fun x : ℕ × ((ℕ → ℝ) × ℝ) => g x.1 x.2.1 x.2.2 :=
    fun g hg => measurable_from_prod_countable_right fun a => hg a
  have hRsum1 : Summable fun m => p ^ m * ∫ ω, |R 0 m ω| ∂P := by
    refine Summable.of_nonneg_of_le (fun m => mul_nonneg (pow_nonneg hp0 m)
      (integral_nonneg fun _ => abs_nonneg _)) (fun m => ?_) hRsum
    have hI : 0 ≤ p ^ m * ∫ ω, |R 0 m ω| ∂P :=
      mul_nonneg (pow_nonneg hp0 m) (integral_nonneg fun _ => abs_nonneg _)
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith
  have h1 := firstReturn_spec hp0 hp1 hk hlaw hR hRmean hRsum1 hRind hT hTmean
  have h2 := sumReturns_spec hp0 hp1 hk hlaw hR hRmean hRsum hRind hT hTmean hTind
  have h3 := integral_cast hp0 hp1 hk hlaw
  have hf1 := hmeas (fun a r c => ∑ m ∈ range (a - 1), r m + c) fun a =>
    (Finset.measurable_sum _ fun m _ => (measurable_pi_apply m).comp measurable_fst).add
      measurable_snd
  have hf2 := hmeas (fun a r c => ∑ i ∈ range a, (∑ m ∈ Ico i (a - 1), r m + c)) fun a =>
    Finset.measurable_sum _ fun i _ =>
      (Finset.measurable_sum _ fun m _ => (measurable_pi_apply m).comp measurable_fst).add
        measurable_snd
  have hf3 := hmeas (fun a _ _ => (a : ℝ)) fun a => measurable_const
  filter_upwards [hslln _ hf1 h1.1, hslln _ hf2 h2.1, hslln _ hf3 h3.1] with ω hω1 hω2 hω3
  have h1p : (1 - p) ≠ 0 := by linarith
  refine ⟨?_, ?_⟩
  · have hV : ∫ ω, (∑ m ∈ range (k 0 ω - 1), R 0 m ω + T 0 ω) ∂P = ρ * p / (1 - p) + τ := h1.2
    rw [← hV]
    refine hω1.congr fun N => ?_
    simp only [e, smul_eq_mul]
    rw [div_eq_inv_mul]
  · have hK : ∫ ω, (k 0 ω : ℝ) ∂P ≠ 0 := by
      rw [h3.2]
      exact one_div_ne_zero h1p
    have := hω2.div hω3 hK
    have hlim : (∫ ω, ∑ i ∈ range (k 0 ω), (∑ m ∈ Ico i (k 0 ω - 1), R 0 m ω + T 0 ω) ∂P) /
        ∫ ω, (k 0 ω : ℝ) ∂P = ρ * p / (1 - p) + τ := by
      rw [h2.2, h3.2]
      field_simp
    rw [← hlim]
    refine this.congr fun N => ?_
    simp only [e, smul_eq_mul, Pi.div_apply]
    rcases Nat.eq_zero_or_pos N with hN | hN
    · simp [hN]
    · rw [mul_div_mul_left _ _ (inv_ne_zero (Nat.cast_ne_zero.2 hN.ne'))]

end MathlibExt.Probability.MonteCarloVisits

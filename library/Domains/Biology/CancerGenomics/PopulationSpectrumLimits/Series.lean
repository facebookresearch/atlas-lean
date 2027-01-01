/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.PopulationSpectrumLimits.Characteristic
import Mathlib.Probability.Moments.Variance

/-!
# Series of generation totals

Counting measure on the generation index gives both almost sure summability and
the exchange with expectation. We apply this to discounted births above the growth
rate and to differences of successive generation weights at the growth rate.
-/

open Real Filter Topology MeasureTheory ProbabilityTheory
open Domains.Biology.CancerGenomics.ExponentialPopulationSFS

namespace Domains.Biology.CancerGenomics.PopulationSpectrumLimits

noncomputable section

variable {u : PMF ℕ} {a q r A : ℝ}

/-- For measurable, integrable tree observables with summable integrals of
their norms, the series converges absolutely almost surely. The sum is integrable
with expectation equal to the sum of integrals. This combines `integrable_prod_iff`
and `integral_tsum_of_summable_integral_norm`. -/
public theorem tree_series {F : ℕ → Noise → ℝ} (hm : ∀ n, Measurable (F n))
    (hi : ∀ n, Integrable (F n) (noiseLaw u))
    (h : Summable fun n ↦ ∫ ω, ‖F n ω‖ ∂noiseLaw u) :
    (∀ᵐ ω ∂noiseLaw u, Summable fun n ↦ F n ω) ∧
    Integrable (fun ω ↦ ∑' n, F n ω) (noiseLaw u) ∧
    (∫ ω, ∑' n, F n ω ∂noiseLaw u) = ∑' n, ∫ ω, F n ω ∂noiseLaw u := by
  have hm' : Measurable (Function.uncurry F) := measurable_from_prod_countable_right hm
  have hp : Integrable (Function.uncurry F) (Measure.count.prod (noiseLaw u)) := by
    refine (integrable_prod_iff hm'.aestronglyMeasurable).2 ⟨ae_of_all _ hi, ?_⟩
    exact integrable_count_iff.mpr (summable_norm_iff.mpr h)
  refine ⟨?_, hp.integral_prod_right.congr ?_, (integral_tsum_of_summable_integral_norm hi h).symm⟩
  · filter_upwards [hp.prod_left_ae] with ω hω
    exact summable_norm_iff.mp (integrable_count_iff.mp hω)
  · filter_upwards [hp.prod_left_ae] with ω hω
    simpa [measureReal_def] using integral_countable hω

/-- For a sequence of square integrable observables with second moments bounded
by `A * d ^ n * exp (q * t)`, where `0 ≤ A` and `0 ≤ d < 1`, the first absolute
moments are summable with sum at most `√A * exp (q * t / 2) / (1 - √d)`,
by `variance_eq_sub`. -/
public theorem sum_moment {F : ℕ → Noise → ℝ} {d t : ℝ} (hA : 0 ≤ A) (hd : 0 ≤ d)
    (hd' : d < 1) (hF : ∀ n, MemLp (F n) 2 (noiseLaw u))
    (hb : ∀ n, (∫ ω, (F n ω) ^ 2 ∂noiseLaw u) ≤ A * d ^ n * exp (q * t)) :
    (Summable fun n ↦ ∫ ω, ‖F n ω‖ ∂noiseLaw u) ∧
    (∑' n, ∫ ω, ‖F n ω‖ ∂noiseLaw u) ≤ √A * exp (q * t / 2) / (1 - √d) := by
  have hs : √d < 1 := by nlinarith [Real.sq_sqrt hd]
  have hg := (hasSum_geometric_of_lt_one (sqrt_nonneg d) hs).mul_left (√A * exp (q * t / 2))
  have he (n : ℕ) : (∫ ω, ‖F n ω‖ ∂noiseLaw u) ≤ √A * exp (q * t / 2) * √d ^ n := by
    have hv := variance_nonneg (fun ω ↦ ‖F n ω‖) (noiseLaw u)
    rw [variance_eq_sub (hF n).norm] at hv
    simp only [Real.norm_eq_abs, Pi.pow_apply, sq_abs] at hv ⊢
    have hsq : (√A * exp (q * t / 2) * √d ^ n) ^ 2 = A * d ^ n * exp (q * t) := by
      rw [mul_pow, mul_pow, sq_sqrt hA, pow_two (exp _), ← exp_add, add_halves, ← pow_mul,
        mul_comm n, pow_mul, sq_sqrt hd, mul_right_comm]
    exact le_of_sq_le_sq (by rw [hsq]; exact (sub_nonneg.mp hv).trans (hb n)) (by positivity)
  have hsum := Summable.of_nonneg_of_le
    (fun n ↦ integral_nonneg fun ω ↦ norm_nonneg (F n ω)) he hg.summable
  exact ⟨hsum, (hsum.tsum_le_tsum he hg.summable).trans_eq
    (hg.tsum_eq.trans (div_eq_mul_inv _ _).symm)⟩

/-- The weight is measurable at every depth and for arbitrary real rates. -/
public theorem measurable_weight (a q : ℝ) (n : ℕ) : Measurable (weight a q n) :=
  (measurable_generation (V := fun s _ ↦ exp (q * s)) (by unfold Function.uncurry; fun_prop)
    a n).of_uncurry_left

/-- Going down one level discounts the sum over all actual children by the
root lifetime factor, even when there are no children. -/
public theorem weight_succ (a q : ℝ) (n : ℕ) (ω : Noise) :
    weight a q (n + 1) ω = exp (-(q * lifetime a ω [])) *
      ∑ i ∈ Finset.range (offspring ω []), weight a q n (below [i] ω) := by
  simp only [weight, generation, childSum, zero_sub, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [generation_exp, mul_neg]
  rfl

/-- At positive lifetime rate and nonnegative discount, with square integrable
offspring, the depth-`n` birth discount is integrable with mean `ratio a q u ^ n`. -/
public theorem weight_integral (ha : 0 < a) (hq : 0 ≤ q)
    (hk : MemLp (fun k : ℕ ↦ (k : ℝ)) 2 u.toMeasure) (n : ℕ) :
    Integrable (weight a q n) (noiseLaw u) ∧
    (∫ ω, weight a q n ω ∂noiseLaw u) = ratio a q u ^ n := by
  let := isProbabilityMeasure_expMeasure ha
  induction n with
  | zero => rw [show weight a q 0 = fun _ ↦ 1 by ext; simp [weight, generation]]; simp
  | succ n ih =>
    let S (z : (ℝ × ℕ) × (ℕ → Noise)) :=
      exp (-(q * z.1.1)) * ∑ i ∈ Finset.range z.1.2, weight a q n (z.2 i)
    have hm : Measurable S := by
      have h : Measurable (fun z : ℕ × (ℕ → Noise) ↦
          ∑ i ∈ Finset.range z.1, weight a q n (z.2 i)) :=
        measurable_from_prod_countable_right fun k ↦
          Finset.measurable_fun_sum (f := fun i (w : ℕ → Noise) ↦ weight a q n (w i))
            (Finset.range k) fun i _ ↦ (measurable_weight a q n).comp (measurable_pi_apply i)
      exact (show Measurable (fun z : (ℝ × ℕ) × (ℕ → Noise) ↦ exp (-(q * z.1.1))) by
        fun_prop).mul (h.comp (measurable_fst.snd.prodMk measurable_snd))
    have hi (p : ℝ × ℕ) := integral_childSum (V := fun _ ↦ weight a q n) (s := 0) ih.1 p.2
    have hj : (fun p ↦ ∫ w, S (p, w) ∂forestLaw u) =
        fun p ↦ exp (-(q * p.1)) * (p.2 : ℝ) * ratio a q u ^ n := by
      funext p
      dsimp only [S]
      rw [integral_const_mul]
      change _ * (∫ w, childSum (fun _ ↦ weight a q n) 0 p.2 w ∂forestLaw u) = _
      rw [(hi p).2, ih.2, mul_assoc]
    obtain ⟨hd, he⟩ := child_discount ha hq hk
    obtain ⟨hint, hval⟩ := integrate_forest (u := u) ha hm
      (fun z ↦ mul_nonneg (exp_pos _).le (Finset.sum_nonneg fun _ _ ↦ weight_nonneg ..))
      (fun p ↦ (hi p).1.const_mul (exp (-(q * p.1)))) (by rw [hj]; exact hd.mul_const _)
    rw [show weight a q (n + 1) =
      S ∘ (fun ω ↦ ((lifetime a ω [], offspring ω []), fun i ↦ below [i] ω)) from
        funext (weight_succ a q n)]
    refine ⟨(split_preserves ha u).integrable_comp_of_integrable hint, hval.trans ?_⟩
    rw [hj, integral_mul_const, he, pow_succ']

/-- When the lifetime rate is positive, the mean exceeds one, and the count is
square integrable, birth discounts at any rate above growth sum almost surely
over all depths. -/
public theorem summable_weight (ha : 0 < a) (hm : 1 < offspringMean u)
    (hk : MemLp (fun k : ℕ ↦ (k : ℝ)) 2 u.toMeasure) (hq : growthRate a u < q) :
    ∀ᵐ ω ∂noiseLaw u, Summable fun n ↦ weight a q n ω := by
  have hr : 0 < growthRate a u := mul_pos ha (sub_pos.mpr hm)
  have h := weight_integral ha (hr.trans hq).le hk
  obtain ⟨hd, hd'⟩ := ratio_bounds ha hm hq
  apply (tree_series (measurable_weight a q) (fun n ↦ (h n).1) _).1
  simp_rw [Real.norm_eq_abs, abs_of_nonneg (weight_nonneg ..), fun n ↦ (h n).2]
  exact summable_geometric_of_lt_one hd hd'

/-- The initial weight plus the series of generation weight differences, using
the real `tsum` convention on paths where this series is not summable. -/
@[expose] public def generationLimit (a r : ℝ) (ω : Noise) : ℝ :=
  1 + ∑' n, (weight a r (n + 1) ω - weight a r n ω)

/-- The generation limit defined by the series is measurable for all parameters. -/
public theorem measurable_generationLimit (a r : ℝ) : Measurable (generationLimit a r) :=
  measurable_const.add (Measurable.tsum fun n ↦
    (measurable_weight a r (n + 1)).sub (measurable_weight a r n))

private def changeAt (a r s : ℝ) (ω : Noise) : ℝ :=
  (weight a r 1 ω - 1) * exp (r * s)

private theorem change_eq (a r : ℝ) (n : ℕ) (s : ℝ) (ω : Noise) :
    generation a (changeAt a r) n s ω =
      (weight a r (n + 1) ω - weight a r n ω) * exp (r * s) := by
  induction n generalizing s ω with
  | zero => simp [generation, changeAt, show weight a r 0 ω = 1 by simp [weight, generation]]
  | succ n ih =>
    rw [weight_succ a r (n + 1), weight_succ a r n, ← mul_sub, ← Finset.sum_sub_distrib,
      Finset.mul_sum, Finset.sum_mul]
    simp only [generation, childSum]
    apply Finset.sum_congr rfl
    intro i _
    rw [ih, mul_sub r, sub_eq_add_neg (r * s), exp_add]
    ring

private theorem change_memLp (ha : 0 < a) (hr : 0 < r)
    (hk : MemLp (fun k : ℕ ↦ (k : ℝ)) 2 u.toMeasure) :
    MemLp (fun ω ↦ weight a r 1 ω - 1) 2 (noiseLaw u) := by
  have hi : MemLp (weight a r 1) 2 (noiseLaw u) := by
    apply (count_memLp ha hk).mono (measurable_weight ..).aestronglyMeasurable
    filter_upwards with ω
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (weight_nonneg ..), Nat.abs_cast,
      weight_succ]
    simp only [show ∀ w, weight a r 0 w = 1 by simp [weight, generation], Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_one]
    exact mul_le_of_le_one_left (Nat.cast_nonneg _)
      (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hr.le (lifetime_nonneg ha ω []))))
  exact hi.sub (memLp_const 1)

/-- For positive lifetime and growth rates related by `m * a = a + r` and square
integrable offspring, the birth weights converge almost surely to the integrable
series limit of mean one. -/
public theorem generation_limit (ha : 0 < a) (hr : 0 < r)
    (hm : offspringMean u * a = a + r) (hk : MemLp (fun k : ℕ ↦ (k : ℝ)) 2 u.toMeasure) :
    (∀ᵐ ω ∂noiseLaw u, Tendsto (fun n ↦ weight a r n ω) atTop (𝓝 (generationLimit a r ω))) ∧
    Integrable (generationLimit a r) (noiseLaw u) ∧
    (∫ ω, generationLimit a r ω ∂noiseLaw u) = 1 := by
  have hmean : 1 < offspringMean u := by
    by_contra! h
    linarith [mul_le_mul_of_nonneg_right h ha.le]
  have hratio : ratio a r u = 1 := by
    unfold ratio
    rw [div_mul_eq_mul_div, mul_comm a, hm, div_self (by positivity)]
  obtain ⟨hd, hd'⟩ := ratio_bounds ha hmean (q := 2 * r) (by unfold growthRate; linarith)
  have hl := change_memLp ha hr hk
  let F (n : ℕ) (ω : Noise) := weight a r (n + 1) ω - weight a r n ω
  let A := ∫ ω, (weight a r 1 ω - 1) ^ 2 ∂noiseLaw u
  have hm' : Measurable (Function.uncurry (changeAt a r)) := by
    exact (((measurable_weight a r 1).comp measurable_snd).sub measurable_const).mul
      (show Measurable (fun p : ℝ × Noise ↦ exp (r * p.1)) by fun_prop)
  have hV (s : ℝ) : MemLp (changeAt a r s) 2 (noiseLaw u) ∧
      (∫ ω, changeAt a r s ω ∂noiseLaw u) = 0 ∧
      (∫ ω, (changeAt a r s ω) ^ 2 ∂noiseLaw u) ≤ A * exp (2 * r * s) := by
    refine ⟨hl.mul_const _, ?_, le_of_eq ?_⟩
    · unfold changeAt
      obtain ⟨hi, he⟩ := weight_integral ha hr.le hk 1
      rw [integral_mul_const, integral_sub hi (integrable_const _), he, hratio]
      simp
    · unfold changeAt A
      simp_rw [mul_pow, integral_mul_const, pow_two (exp _), ← exp_add, ← two_mul, mul_assoc]
  have h (n : ℕ) := second_generation ha (q := 2 * r) (by positivity) hk hm' hV n 0
  have hchange (n : ℕ) : generation a (changeAt a r) n 0 = F n := by
    funext ω
    simp [change_eq, F]
  simp only [hchange, mul_zero, exp_zero, mul_one] at h
  have hsum : Summable fun n ↦ ∫ ω, ‖F n ω‖ ∂noiseLaw u := by
    apply (sum_moment (t := 0) (q := 2 * r) (A := A) (integral_nonneg fun _ ↦ sq_nonneg _)
      hd hd' (fun n ↦ (h n).1) _).1
    intro n
    simpa only [mul_zero, exp_zero, mul_one] using (h n).2.2
  obtain ⟨hs, hi, he⟩ := tree_series (F := F)
    (fun n ↦ (measurable_weight ..).sub (measurable_weight ..))
    (fun n ↦ (h n).1.integrable (by norm_num)) hsum
  refine ⟨?_, (integrable_const (1 : ℝ)).add hi, ?_⟩
  · filter_upwards [hs] with ω hω
    have heq (n : ℕ) : 1 + ∑ k ∈ Finset.range n, F k ω = weight a r n ω := by
      unfold F
      rw [Finset.sum_range_sub (fun k ↦ weight a r k ω),
        show weight a r 0 ω = 1 by simp [weight, generation]]
      ring
    exact ((tendsto_const_nhds (x := (1 : ℝ))).add hω.hasSum.tendsto_sum_nat).congr heq
  · change (∫ ω, 1 + ∑' n, F n ω ∂noiseLaw u) = 1
    rw [integral_add (integrable_const _) hi, he]
    have hz (n : ℕ) : (∫ ω, F n ω ∂noiseLaw u) = 0 := (h n).2.1
    simp [hz]

end

end Domains.Biology.CancerGenomics.PopulationSpectrumLimits

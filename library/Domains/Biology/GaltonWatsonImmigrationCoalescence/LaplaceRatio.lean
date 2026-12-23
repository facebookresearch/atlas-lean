/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Independence.Integration
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Laplace representation of squared family shares

For a finite measure and nonnegative measurable functions `A` and `S` with `A ≤ S²`, the
integral of `A / S²` equals the Laplace integral of the tilted numerator. For finitely many
independent, nonnegative measurable family sizes on a probability space, the integrand factors
into their individual transforms without any moment assumption.
-/

namespace WantedExt.Biology.GaltonWatsonImmigrationCoalescenceWanted

open MeasureTheory ProbabilityTheory Real Set

private theorem laplace_kernel {s : ℝ} (hs : 0 < s) :
    (∫ t : ℝ in Ioi 0, t * exp (-(s * t))) = 1 / s ^ 2 := by
  have hg := Real.Gamma_nat_eq_factorial 1
  norm_num at hg
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (by norm_num) hs
  norm_num [hg, div_pow] at h
  simpa only [one_div] using h

private theorem weighted_kernel {a s : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s) (has : a ≤ s ^ 2) :
    (∫ t : ℝ in Ioi 0, a * (t * exp (-(s * t)))) = a / s ^ 2 ∧
      IntegrableOn (fun t : ℝ => a * (t * exp (-(s * t)))) (Ioi 0) := by
  obtain rfl | hpos := eq_or_lt_of_le hs
  · have hz : a = 0 := le_antisymm (by simpa using has) ha
    simp [hz, IntegrableOn]
  · have hi : IntegrableOn (fun t : ℝ => t * exp (-(s * t))) (Ioi 0) := by
      by_contra hn
      exact (one_div_ne_zero (pow_ne_zero 2 hpos.ne'))
        ((laplace_kernel hpos).symm.trans (integral_undef hn))
    exact ⟨by rw [integral_const_mul, laplace_kernel hpos]; ring, hi.const_mul a⟩

/-- The expected ratio `A / S²` as a one-dimensional Laplace integral. The ratio at zero
is zero, and `A ≤ S²` ensures absolute integrability without a moment assumption on `S`. -/
public theorem integral_div_sq_eq_laplace {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] {A S : Ω → ℝ} (hA : Measurable A) (hS : Measurable S)
    (ha : ∀ x, 0 ≤ A x) (hs : ∀ x, 0 ≤ S x) (has : ∀ x, A x ≤ S x ^ 2) :
    (∫ x, A x / S x ^ 2 ∂P) = ∫ t : ℝ in Ioi 0, t * ∫ x, A x * exp (-(S x * t)) ∂P := by
  let K (x : Ω) (t : ℝ) := A x * (t * exp (-(S x * t)))
  let T : Measure ℝ := volume.restrict (Ioi 0)
  have hmeas : Measurable (Function.uncurry K) := by dsimp [K, Function.uncurry]; fun_prop
  have inner (x : Ω) : (∫ t, K x t ∂T) = A x / S x ^ 2 ∧ Integrable (K x) T :=
    weighted_kernel (ha x) (hs x) (has x)
  have hi : Integrable (Function.uncurry K) (P.prod T) := by
    apply (integrable_prod_iff hmeas.aestronglyMeasurable).2
    refine ⟨ae_of_all _ (fun x => (inner x).2), ?_⟩
    have hnorm (x : Ω) : (∫ t, ‖K x t‖ ∂T) = A x / S x ^ 2 := by
      refine (integral_congr_ae ?_).trans (inner x).1
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
      exact Real.norm_of_nonneg (mul_nonneg (ha x) (mul_nonneg ht.le (exp_pos _).le))
    simp_rw [Function.uncurry_apply_pair, hnorm]
    apply Integrable.of_bound (hA.div (hS.pow_const 2)).aestronglyMeasurable 1
    refine ae_of_all _ fun x => ?_
    change ‖A x / S x ^ 2‖ ≤ 1
    rw [Real.norm_of_nonneg (div_nonneg (ha x) (sq_nonneg _))]
    exact div_le_one_of_le₀ (has x) (sq_nonneg _)
  simp_rw [← fun x => (inner x).1]
  rw [integral_integral_swap hi]
  apply integral_congr_ae
  refine ae_of_all _ fun t => ?_
  change (∫ x, K x t ∂P) = t * ∫ x, A x * exp (-(S x * t)) ∂P
  rw [← integral_const_mul]
  exact integral_congr_ae <| ae_of_all _ fun x => mul_left_comm ..

private theorem tilted_bound {s t : ℝ} (hs : 0 ≤ s) (ht : 0 < t) :
    s ^ 2 * exp (-(s * t)) ≤ 2 / t ^ 2 := by
  rw [exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (exp_pos _) (sq_pos_of_pos ht)]
  have h := Real.pow_div_factorial_le_exp (s * t) (mul_nonneg hs ht.le) 2
  norm_num [mul_pow] at h
  linarith

/-- For independent family sizes, the Laplace representation factors into one tilted second
moment and the ordinary Laplace transforms of all the other families, summed over the choice
of the distinguished family. No second moment of the unweighted family sizes is needed. -/
public theorem integral_family_shares {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ι → Ω → ℝ) (hX : ∀ i, Measurable (X i))
    (hpos : ∀ i x, 0 ≤ X i x) (hind : iIndepFun X P) :
    (∫ x, (∑ i, (X i x) ^ 2) / (∑ i, X i x) ^ 2 ∂P) = ∫ t : ℝ in Ioi 0, t *
      ∑ i, (∫ x, (X i x) ^ 2 * exp (-(X i x * t)) ∂P) *
        ∏ j ∈ Finset.univ.erase i, ∫ x, exp (-(X j x * t)) ∂P := by
  let S (x : Ω) := ∑ i, X i x
  have hs (x : Ω) : 0 ≤ S x := Finset.sum_nonneg fun i _ => hpos i x
  have ha (x : Ω) : (∑ i, (X i x) ^ 2) ≤ S x ^ 2 :=
    Finset.sum_sq_le_sq_sum_of_nonneg (fun i _ => hpos i x)
  rw [integral_div_sq_eq_laplace P (S := S) (by fun_prop) (by dsimp [S]; fun_prop)
    (fun x => Finset.sum_nonneg fun i _ => sq_nonneg (X i x)) hs ha]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  simp_rw [Finset.sum_mul]
  rw [integral_finsetSum]
  · apply congrArg (t * ·)
    apply Finset.sum_congr rfl
    intro i _
    let f (j : ι) (v : ℝ) := (if j = i then v ^ 2 else 1) * exp (-(v * t))
    have hf (j : ι) : Measurable (f j) := by
      by_cases hj : j = i
      · simp only [f, ite_eq_left hj]; fun_prop
      · simp only [f, ite_eq_right hj, one_mul]; fun_prop
    have he := hind.integral_fun_prod_comp (f := f) (fun j => (hX j).aemeasurable)
      (fun j => (hf j).aestronglyMeasurable)
    have heq (x : Ω) : (∏ j, f j (X j x)) = (X i x) ^ 2 * exp (-(S x * t)) := by
      simp only [f, Finset.prod_mul_distrib, ← Real.exp_sum, S]
      simp [Finset.sum_mul]
    simp_rw [heq] at he
    rw [he, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    congr 1
    · simp [f]
    · apply Finset.prod_congr rfl
      intro j hj
      simp [f, (Finset.mem_erase.mp hj).1]
  · intro i _
    apply Integrable.of_bound (by dsimp [S]; fun_prop) (2 / t ^ 2)
    refine ae_of_all _ fun x => ?_
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (exp_pos _).le)]
    have hle : X i x ≤ S x := Finset.single_le_sum (fun j _ => hpos j x) (Finset.mem_univ i)
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hpos i x) hle 2) (exp_pos _).le).trans
      (tilted_bound (hs x) ht)

end WantedExt.Biology.GaltonWatsonImmigrationCoalescenceWanted

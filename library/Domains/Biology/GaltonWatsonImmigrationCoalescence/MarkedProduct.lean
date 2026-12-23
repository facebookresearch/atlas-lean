/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Independence.Integration

/-!
# One marked factor in a finite independent product

For independent, a.e. measurable inputs, take finitely many measurable weights `0 ≤ Lᵢ ≤ 1` and
measurable marks `Uᵢ` with `Lᵢ Uᵢ` integrable. If each weighted mark has integral `mᵢ` times the
integral of `Lᵢ`, the integral of `(∏ Lᵢ)(∑ Uᵢ)` is `∑ mᵢ` times the product of the weight
integrals.
-/

namespace WantedExt.Biology.GaltonWatsonImmigrationCoalescenceWanted

open MeasureTheory ProbabilityTheory Finset

/-- A finite product of Laplace factors with one additive mark. Only the individually
weighted marks need be integrable, not the marks before exponential tilting. -/
public theorem marked_product {Ω ι E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} {X : ι → Ω → E} (T : Finset ι)
    (hX : ∀ i, AEMeasurable (X i) P) (hi : iIndepFun X P) (L U : ι → E → ℝ)
    (hL : ∀ i, Measurable (L i)) (hU : ∀ i, Measurable (U i))
    (h0 : ∀ i x, 0 ≤ L i x) (h1 : ∀ i x, L i x ≤ 1)
    (hI : ∀ i ∈ T, Integrable (fun x => L i (X i x) * U i (X i x)) P)
    (L0 L1 : ι → ℝ) (hL0 : ∀ i ∈ T, (∫ x, L i (X i x) ∂P) = L0 i)
    (hL1 : ∀ i ∈ T, (∫ x, L i (X i x) * U i (X i x) ∂P) = L0 i * L1 i) :
    (∫ x, (∏ i ∈ T, L i (X i x)) * ∑ i ∈ T, U i (X i x) ∂P) =
      (∏ i ∈ T, L0 i) * ∑ i ∈ T, L1 i := by
  classical
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum]
  · apply sum_congr rfl
    intro i hiT
    let f (j : T) (y : E) := L j y * (if j.val = i then U j y else 1)
    have hf (j) : Measurable (f j) := by
      by_cases h : j.val = i
      · simpa only [f, ite_eq_left h, Pi.mul_def] using (hL j).mul (hU j)
      · simpa only [f, ite_eq_right h, mul_one] using hL j
    have h := (hi.precomp (Subtype.val_injective (p := fun j => j ∈ T))).integral_fun_prod_comp
      (f := f) (fun j => hX j) (fun j => (hf j).aestronglyMeasurable)
    have hprod (x : Ω) : (∏ j : T, f j (X j x)) = (∏ j ∈ T, L j (X j x)) * U i (X i x) := by
      simp only [f, prod_mul_distrib, prod_coe_sort T (fun j => L j (X j x)),
        prod_coe_sort T (fun j => if j = i then U j (X j x) else 1), prod_ite_eq', hiT, ite_true]
    have hav (j : T) : (∫ x, f j (X j x) ∂P) = L0 j * (if j.val = i then L1 j else 1) := by
      by_cases h : j.val = i
      · simpa only [f, ite_eq_left h] using hL1 j j.prop
      · simpa only [f, ite_eq_right h, mul_one] using hL0 j j.prop
    simp_rw [hprod, hav] at h
    simpa only [prod_mul_distrib, prod_coe_sort T L0, prod_coe_sort T (fun j =>
      if j = i then L1 j else 1),
      prod_ite_eq', hiT, ite_true] using h
  · intro i hiT
    have hm (j) := (hL j).comp_aemeasurable (hX j)
    apply (hI i hiT).norm.mono' (((T.aemeasurable_fun_prod (fun j _ => hm j)).mul
      ((hU i).comp_aemeasurable (hX i))).aestronglyMeasurable)
    apply ae_of_all
    intro x
    change ‖(∏ j ∈ T, L j (X j x)) * U i (X i x)‖ ≤ ‖L i (X i x) * U i (X i x)‖
    rw [← mul_prod_erase _ _ hiT, norm_mul, norm_mul, norm_mul,
      Real.norm_of_nonneg (h0 i _), Real.norm_of_nonneg (prod_nonneg fun j _ => h0 j _)]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact mul_le_of_le_one_right (h0 i _) (prod_le_one₀ (fun j _ => h0 j _) (fun j _ => h1 j _))

end WantedExt.Biology.GaltonWatsonImmigrationCoalescenceWanted

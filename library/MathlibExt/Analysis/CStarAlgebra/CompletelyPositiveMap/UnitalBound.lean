/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import MathlibExt.Analysis.CStarAlgebra.CompletelyPositiveMap.FiniteGram
public import MathlibExt.Analysis.CStarAlgebra.CompletelyPositiveMap.Bounded
public import Mathlib.Analysis.CStarAlgebra.PositiveLinearMap
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Tactic.NoncommRing

/-!
# Contractivity of subunital completely positive maps

A completely positive map φ between unital complex C-star algebras with φ(1) ≤ 1
satisfies star (φ a) * φ a ≤ φ (star a * a), and one with ‖φ(1)‖ ≤ 1 satisfies
‖φ a‖ ≤ ‖a‖. Unit-preserving maps (φ(1) = 1) are the special case named by the
`_of_unital` theorems. Both hypotheses are sharp: each follows from the matching conclusion.
The estimates use the existing star-compatible orders. Either algebra may be zero.
-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open scoped CStarAlgebra BigOperators

namespace CompletelyPositiveMap

universe uA uB
variable {A : Type uA} {B : Type uB} [CStarAlgebra A] [CStarAlgebra B]
variable [PartialOrder A] [StarOrderedRing A] [PartialOrder B] [StarOrderedRing B]

/-- Let A and B be complex C-star algebras with orders compatible with star. If φ : A → B is
completely positive and φ(1) ≤ 1, then φ(a)* φ(a) ≤ φ(a* a) for every a. The unital case
φ(1) = 1 is a special case, and the hypothesis is sharp: the conclusion at a = 1 implies it. -/
theorem star_mul_self_le_map_star_mul_self_of_unital
    (phi : A →CP B) (hUnit : phi 1 ≤ 1) (a : A) :
    star (phi a) * phi a ≤ phi (star a * a) := by
  have hGram := phi.finite_gram_nonneg
    (a := (![a, 1] : Fin 2 → A)) (b := (![1, -phi a] : Fin 2 → B))
  have hExpression :
      (∑ i : Fin 2, ∑ j : Fin 2,
        star ((![1, -phi a] : Fin 2 → B) i) *
          phi (star ((![a, 1] : Fin 2 → A) i) * (![a, 1] : Fin 2 → A) j) *
          (![1, -phi a] : Fin 2 → B) j) =
        phi (star a * a) - star (phi a) * phi a - star (phi a) * phi a +
          star (phi a) * phi 1 * phi a := by
    have hs1 : star (phi 1) = phi 1 := by rw [← map_star, star_one]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      star_one, star_neg, one_mul, mul_one, map_star, hs1]
    noncomm_ring
  rw [hExpression] at hGram
  have hConj : star (phi a) * phi 1 * phi a ≤ star (phi a) * phi a := by
    simpa only [mul_one] using star_left_conjugate_le_conjugate hUnit (phi a)
  have hSub : 0 ≤ phi (star a * a) - star (phi a) * phi a :=
    calc (0 : B) ≤ _ := hGram
      _ ≤ phi (star a * a) - star (phi a) * phi a - star (phi a) * phi a +
            star (phi a) * phi a := add_le_add le_rfl hConj
      _ = phi (star a * a) - star (phi a) * phi a := by abel
  exact sub_nonneg.mp hSub

/-- For complex C-star algebras A and B with orders compatible with star, a completely positive
map φ with ‖φ(1)‖ ≤ 1 satisfies ‖φ(a)‖ ≤ ‖a‖ for every a. The unital case φ(1) = 1 is a special
case, and the hypothesis is sharp: the conclusion at a = 1 implies it. Zero algebras are
allowed. -/
theorem norm_apply_le_of_unital (phi : A →CP B) (hUnit : ‖phi 1‖ ≤ 1) (a : A) :
    ‖phi a‖ ≤ ‖a‖ := by
  have hOneNonneg : 0 ≤ phi 1 := by
    simpa only [star_one, one_mul] using map_nonneg phi (star_mul_self_nonneg (1 : A))
  have hLe : phi 1 ≤ 1 :=
    (CStarAlgebra.norm_le_one_iff_of_nonneg (phi 1) hOneNonneg).mp hUnit
  have hOrder := star_mul_self_le_map_star_mul_self_of_unital phi hLe a
  have hNorm := CStarAlgebra.norm_le_norm_of_le_of_nonneg hOrder
    (star_mul_self_nonneg (phi a))
  have hPositiveBound := PositiveLinearMap.norm_apply_le_of_nonneg
    (PositiveLinearMap.ofClass phi) (star a * a) (star_mul_self_nonneg a)
  have hOne : ‖(PositiveLinearMap.ofClass phi) 1‖ ≤ 1 := by
    change ‖phi 1‖ ≤ 1
    exact hUnit
  have hBound : ‖phi (star a * a)‖ ≤ ‖a‖ ^ 2 := by
    calc
      ‖phi (star a * a)‖ ≤ ‖(PositiveLinearMap.ofClass phi) 1‖ * ‖star a * a‖ :=
        hPositiveBound
      _ ≤ 1 * ‖star a * a‖ := mul_le_mul_of_nonneg_right hOne (norm_nonneg _)
      _ = ‖a‖ ^ 2 := by rw [one_mul, CStarRing.norm_star_mul_self, pow_two]
  rw [CStarRing.norm_star_mul_self] at hNorm
  have hSquare : ‖phi a‖ ^ 2 ≤ ‖a‖ ^ 2 := by
    simpa only [pow_two] using hNorm.trans hBound
  nlinarith [norm_nonneg (phi a), norm_nonneg a]

/-- For complex C-star algebras A and B with orders compatible with star, let φ : A → B be
completely positive with ‖φ(1)‖ ≤ 1. Its associated continuous complex-linear map has operator
norm at most one. The unital case φ(1) = 1 is a special case. -/
theorem norm_toContinuousLinearMap_le_one_of_unital
    (phi : A →CP B) (hUnit : ‖phi 1‖ ≤ 1) : ‖phi.toContinuousLinearMap‖ ≤ 1 :=
  norm_toContinuousLinearMap_le_one phi (norm_apply_le_of_unital phi hUnit)

omit [PartialOrder A] [StarOrderedRing A] [PartialOrder B] [StarOrderedRing B] in
/-- For complex C-star algebras A and B in their canonical spectral orders, a completely positive
map φ with ‖φ(1)‖ ≤ 1 satisfies ‖φ(a)‖ ≤ ‖a‖ for every a. The unital case φ(1) = 1 is a special
case. -/
theorem norm_canonical_apply_le_of_unital
    (phi : Canonical A B) (hUnit : ‖phi 1‖ ≤ 1) (a : A) : ‖phi a‖ ≤ ‖a‖ := by
  let : PartialOrder A := CStarAlgebra.spectralOrder A
  let : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  let : PartialOrder B := CStarAlgebra.spectralOrder B
  let : StarOrderedRing B := CStarAlgebra.spectralOrderedRing B
  exact norm_apply_le_of_unital phi hUnit a

end CompletelyPositiveMap

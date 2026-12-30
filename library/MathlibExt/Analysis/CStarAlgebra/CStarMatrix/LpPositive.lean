/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`Mathlib/Analysis/CStarAlgebra/CStarMatrix.lean` (Mathlib, `antilipschitzWith_toMatrixAux`):
Copyright (c) 2025 Frédéric Dupuis. All rights reserved.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: Frédéric Dupuis

The norm_le_sum_entry_norm proof adapts the entry-norm estimate.
-/

/-
Author: @toskua
-/
module

public import Mathlib.Analysis.CStarAlgebra.lpSpace
public import Mathlib.Analysis.CStarAlgebra.CStarMatrix
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric

import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/-!
# Positivity of matrices over bounded families

A finite C-star matrix over bounded coefficient families is positive exactly
when every coordinate matrix is positive. An entry-norm estimate and the
canonical square-root bound yield a bounded factorization. The coefficient
algebras may be nonunital or zero, and both index types may be empty.
-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open scoped CStarAlgebra ENNReal BigOperators

namespace lp

universe uI uB
variable {I : Type uI} {B : I → Type uB}
variable [∀ i, NonUnitalNormedRing (B i)] [∀ i, NormedSpace ℂ (B i)]
variable [∀ i, StarAddMonoid (B i)] [∀ i, NormedStarGroup (B i)]

/-- For an arbitrary family Bᵢ of nonunital normed rings that are complex normed spaces with an
isometric additive star, and an index i, coordinate evaluation on lp B ∞ is a nonunital complex
star-algebra homomorphism to Bᵢ. Its function is the stock continuous linear evaluation. The case
of a family of nonunital complex C-star algebras is a special case. -/
def evalNonUnitalStarAlgHom (i : I) : lp B ∞ →⋆ₙₐ[ℂ] B i where
  toFun := lp.evalCLM ℂ B ∞ i
  map_zero' := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl

/-- For nonunital normed rings Bᵢ that are complex normed spaces with an isometric additive star,
a bounded family x ∈ lp B ∞, and an index i, the evaluation star-algebra homomorphism sends x to
xᵢ. The case of nonunital complex C-star algebras Bᵢ is a special case. -/
@[simp]
theorem evalNonUnitalStarAlgHom_apply (i : I) (x : lp B ∞) :
    evalNonUnitalStarAlgHom i x = x i := rfl

end lp

namespace CStarMatrix

open WithCStarModule

universe uI uB uJ
variable {I : Type uI} {B : I → Type uB}

section FintypeIndex

variable {J : Type uJ} [Fintype J]

/-- For a nonunital complex C-star algebra A, a finite index type J, and a C-star matrix M indexed
by J × J, its norm is at most the sum of all entry norms. The empty index is allowed. -/
theorem norm_le_sum_entry_norm {A : Type*} [NonUnitalCStarAlgebra A]
    (M : CStarMatrix J J A) :
    letI : PartialOrder A := CStarAlgebra.spectralOrder A
    letI : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
    ‖M‖ ≤ ∑ j : J, ∑ i : J, ‖M i j‖ := by
  let : PartialOrder A := CStarAlgebra.spectralOrder A
  let : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  classical
  rw [norm_def]
  refine (toCLM M).opNorm_le_bound (by positivity) fun v => ?_
  simp only [toCLM_apply_eq_sum, Finset.sum_mul]
  apply pi_norm_le_sum_norm _ |>.trans
  gcongr with i _
  apply norm_sum_le _ _ |>.trans
  gcongr with j _
  apply norm_mul_le _ _ |>.trans
  rw [mul_comm]
  gcongr
  exact norm_apply_le_norm v j

end FintypeIndex

section Coordinate

variable [∀ i, NonUnitalNormedRing (B i)] [∀ i, NormedSpace ℂ (B i)]
variable [∀ i, StarAddMonoid (B i)] [∀ i, NormedStarGroup (B i)]
variable {J : Type uJ}

/-- For an index type J, a family Bᵢ of nonunital normed rings that are complex normed spaces with
an isometric additive star, and a matrix M over lp B ∞, evaluation at i gives a C-star matrix over
Bᵢ with entries Mₐᵦ(i). The case of a family of nonunital complex C-star algebras is a special
case. -/
def lpCoordinate (M : CStarMatrix J J (lp B ∞)) (i : I) : CStarMatrix J J (B i) :=
  M.map (lp.evalNonUnitalStarAlgHom i)

/-- For a C-star matrix over bounded families in nonunital normed rings Bᵢ that are complex normed
spaces with an isometric additive star, evaluating the coordinate matrix at row a and column b
gives Mₐᵦ(i). The case of nonunital complex C-star algebras Bᵢ is a special case. -/
@[simp]
theorem lpCoordinate_apply (M : CStarMatrix J J (lp B ∞)) (i : I) (a b : J) :
    lpCoordinate M i a b = M a b i := rfl

end Coordinate

variable [∀ i, NonUnitalCStarAlgebra (B i)]
variable {J : Type uJ} [Fintype J]

/-- For a finite C-star matrix M over bounded families in nonunital complex C-star algebras Bᵢ,
every coordinate matrix has norm at most the sum of the lp∞ norms of the entries of M. -/
theorem norm_lpCoordinate_le (M : CStarMatrix J J (lp B ∞)) (i : I) :
    letI : PartialOrder (B i) := CStarAlgebra.spectralOrder (B i)
    letI : StarOrderedRing (B i) := CStarAlgebra.spectralOrderedRing (B i)
    ‖lpCoordinate M i‖ ≤ ∑ b : J, ∑ a : J, ‖M a b‖ := by
  let : PartialOrder (B i) := CStarAlgebra.spectralOrder (B i)
  let : StarOrderedRing (B i) := CStarAlgebra.spectralOrderedRing (B i)
  classical
  apply (norm_le_sum_entry_norm (lpCoordinate M i)).trans
  apply Finset.sum_le_sum
  intro b _
  apply Finset.sum_le_sum
  intro a _
  exact lp.norm_apply_le_norm ENNReal.top_ne_zero (M a b) i

/-- For a finite C-star matrix over bounded families in nonunital complex C-star algebras Bᵢ,
positivity of every coordinate matrix implies positivity of M in the canonical C-star order.
Family indices may be arbitrary or empty. -/
theorem nonneg_of_lpCoordinate_nonneg (M : CStarMatrix J J (lp B ∞)) :
    letI (i : I) : PartialOrder (B i) := CStarAlgebra.spectralOrder (B i)
    letI (i : I) : StarOrderedRing (B i) := CStarAlgebra.spectralOrderedRing (B i)
    letI : PartialOrder (lp B ∞) := CStarAlgebra.spectralOrder (lp B ∞)
    letI : StarOrderedRing (lp B ∞) := CStarAlgebra.spectralOrderedRing (lp B ∞)
    (∀ i : I, 0 ≤ lpCoordinate M i) → 0 ≤ M := by
  let (i : I) : PartialOrder (B i) := CStarAlgebra.spectralOrder (B i)
  let (i : I) : StarOrderedRing (B i) := CStarAlgebra.spectralOrderedRing (B i)
  let : PartialOrder (lp B ∞) := CStarAlgebra.spectralOrder (lp B ∞)
  let : StarOrderedRing (lp B ∞) := CStarAlgebra.spectralOrderedRing (lp B ∞)
  intro hM
  classical
  let (i : I) : NormedSpace ℝ (CStarMatrix J J (B i)) :=
    NormedSpace.restrictScalars ℝ ℂ (CStarMatrix J J (B i))
  let (i : I) : Module ℝ (CStarMatrix J J (B i)) :=
    Module.complexToReal (CStarMatrix J J (B i))
  let (i : I) : IsScalarTower ℝ ℂ (CStarMatrix J J (B i)) :=
    IsScalarTower.restrictScalars ℝ ℂ (CStarMatrix J J (B i))
  let (i : I) : IsScalarTower ℝ (CStarMatrix J J (B i)) (CStarMatrix J J (B i)) :=
    ⟨by
      intro r x y
      change ((r : ℂ) • x) * y = (r : ℂ) • (x * y)
      exact smul_mul_assoc (r : ℂ) x y⟩
  let (i : I) : SMulCommClass ℝ (CStarMatrix J J (B i)) (CStarMatrix J J (B i)) :=
    ⟨by
      intro r x y
      change (r : ℂ) • (x * y) = x * ((r : ℂ) • y)
      exact smul_comm (r : ℂ) x y⟩
  let : NormedSpace ℝ (CStarMatrix J J (lp B ∞)) :=
    NormedSpace.restrictScalars ℝ ℂ (CStarMatrix J J (lp B ∞))
  let : Module ℝ (CStarMatrix J J (lp B ∞)) :=
    Module.complexToReal (CStarMatrix J J (lp B ∞))
  let : IsScalarTower ℝ ℂ (CStarMatrix J J (lp B ∞)) :=
    IsScalarTower.restrictScalars ℝ ℂ (CStarMatrix J J (lp B ∞))
  let : IsScalarTower ℝ (CStarMatrix J J (lp B ∞)) (CStarMatrix J J (lp B ∞)) :=
    ⟨by
      intro r x y
      change ((r : ℂ) • x) * y = (r : ℂ) • (x * y)
      exact smul_mul_assoc (r : ℂ) x y⟩
  let : SMulCommClass ℝ (CStarMatrix J J (lp B ∞)) (CStarMatrix J J (lp B ∞)) :=
    ⟨by
      intro r x y
      change (r : ℂ) • (x * y) = x * ((r : ℂ) • y)
      exact smul_comm (r : ℂ) x y⟩
  let C : ℝ := ∑ b : J, ∑ a : J, ‖M a b‖
  let R : ∀ i : I, CStarMatrix J J (B i) := fun i => CFC.sqrt (lpCoordinate M i)
  have hRBound (i : I) : ‖R i‖ ≤ Real.sqrt C := by
    change ‖CFC.sqrt (lpCoordinate M i)‖ ≤ Real.sqrt C
    rw [CFC.norm_sqrt _ (hM i)]
    exact Real.sqrt_le_sqrt (norm_lpCoordinate_le M i)
  let P : CStarMatrix J J (lp B ∞) := CStarMatrix.ofMatrix (Matrix.of fun a b =>
    ⟨fun i => R i a b, memℓp_infty (by
      refine ⟨Real.sqrt C, ?_⟩
      rintro _ ⟨i, rfl⟩
      exact norm_entry_le_norm.trans (hRBound i))⟩)
  have hFactor : M = star P * P := by
    apply CStarMatrix.ext
    intro a b
    apply lp.ext
    funext i
    have hRoot : star (R i) * R i = lpCoordinate M i := by
      change star (CFC.sqrt (lpCoordinate M i)) * CFC.sqrt (lpCoordinate M i) =
        lpCoordinate M i
      rw [(CFC.sqrt_nonneg (lpCoordinate M i)).isSelfAdjoint.star_eq]
      exact CFC.sqrt_mul_sqrt_self _ (hM i)
    have hEntry := congrArg (fun Q : CStarMatrix J J (B i) => Q a b) hRoot
    simpa only [CStarMatrix.mul_apply, CStarMatrix.star_apply,
      CStarMatrix.ofMatrix_apply, Matrix.of_apply, P, lp.infty_coeFn_mul,
      lp.coeFn_star, lp.coeFn_sum, Pi.star_apply, Pi.mul_apply, Finset.sum_apply,
      lpCoordinate_apply] using hEntry.symm
  exact CStarAlgebra.nonneg_iff_eq_star_mul_self.mpr ⟨P, hFactor⟩

/-- For a finite C-star matrix over bounded families in nonunital complex C-star algebras Bᵢ,
positivity in the canonical order is equivalent to positivity of every coordinate matrix. Both
index types may be empty. -/
theorem nonneg_iff_lpCoordinate_nonneg (M : CStarMatrix J J (lp B ∞)) :
    letI (i : I) : PartialOrder (B i) := CStarAlgebra.spectralOrder (B i)
    letI (i : I) : StarOrderedRing (B i) := CStarAlgebra.spectralOrderedRing (B i)
    letI : PartialOrder (lp B ∞) := CStarAlgebra.spectralOrder (lp B ∞)
    letI : StarOrderedRing (lp B ∞) := CStarAlgebra.spectralOrderedRing (lp B ∞)
    0 ≤ M ↔ ∀ i : I, 0 ≤ lpCoordinate M i := by
  let (i : I) : PartialOrder (B i) := CStarAlgebra.spectralOrder (B i)
  let (i : I) : StarOrderedRing (B i) := CStarAlgebra.spectralOrderedRing (B i)
  let : PartialOrder (lp B ∞) := CStarAlgebra.spectralOrder (lp B ∞)
  let : StarOrderedRing (lp B ∞) := CStarAlgebra.spectralOrderedRing (lp B ∞)
  refine ⟨fun h i => ?_, nonneg_of_lpCoordinate_nonneg M⟩
  exact map_nonneg (CStarMatrix.mapₙₐ (lp.evalNonUnitalStarAlgHom i)) h

end CStarMatrix

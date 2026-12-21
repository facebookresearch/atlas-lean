/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Convex.FenchelDuality

/-!
# Tests for weak Fenchel duality

`weak_duality` bounds a linear program on `ℝ` below by the value of a dual point, and
`weak_duality_matrix` bounds a problem on `ℝ²` whose `f` is not convex, through a `1 × 2` matrix
and its transpose. Both bounds are attained. A last example shows the `EReal` conventions
deciding both sides of `weak_duality_matrix` when `f` is identically `⊤` and `g` identically `⊥`.
-/

namespace MathlibExt.Analysis.Convex.FenchelDuality

open FenchelMoreau
open scoped Matrix

/-- Minimize `3x` subject to `x = 2`, as `f x + g x` with `f x = 3x` and `g` the indicator of
`{2}`. At the dual point `z = -3`, weak duality bounds every primal value below by `6`, which is
the value at `x = 2`. -/
example (x : ℝ) : (6 : EReal) ≤ ((3 * x : ℝ) : EReal) + (if x = 2 then 0 else ⊤) := by
  have h := weak_duality (fun x : ℝ ↦ ((3 * x : ℝ) : EReal))
    (fun y : ℝ ↦ if y = 2 then (0 : EReal) else ⊤) (ContinuousLinearMap.id ℝ ℝ)
    ((-3 : ℝ) • ContinuousLinearMap.id ℝ ℝ) x
  have hg : fenchelConj (fun y : ℝ ↦ if y = 2 then (0 : EReal) else ⊤)
      ((-3 : ℝ) • ContinuousLinearMap.id ℝ ℝ) ≤ ((-6 : ℝ) : EReal) := by
    refine iSup_le fun y ↦ ?_
    by_cases hy : y = 2
    · subst hy
      norm_num
    · simp [hy]
  have hf : fenchelConj (fun x : ℝ ↦ ((3 * x : ℝ) : EReal))
      (-((-3 : ℝ) • ContinuousLinearMap.id ℝ ℝ ∘L ContinuousLinearMap.id ℝ ℝ)) ≤ 0 := by
    refine iSup_le fun y ↦ ?_
    rw [← EReal.coe_sub]
    norm_num
  calc (6 : EReal) = -((-6 : ℝ) : EReal) - 0 := by
        rw [sub_zero, ← EReal.coe_neg, neg_neg]
        rfl
    _ ≤ _ := EReal.sub_le_sub (EReal.neg_le_neg_iff.mpr hg) hf
    _ ≤ _ := h

/-- The function on `ℝ²` that is `0` at the two points `0` and `(1, 1)` and `⊤` elsewhere. It is
not convex: the two points do not form a convex set. -/
private noncomputable def twoPoints (x : EuclideanSpace ℝ (Fin 2)) : EReal :=
  if x = 0 ∨ x = !₂[1, 1] then 0 else ⊤

/-- Minimize `twoPoints x + g (A x)` over `x ∈ ℝ²`, with the `1 × 2` matrix `A = (1 1)` and
`g y = -y₀` on `ℝ¹`. At the dual point `z = -1`, where `-Aᵀz = (1, 1)`, weak duality bounds every
primal value below by `-2`. -/
example (x : EuclideanSpace ℝ (Fin 2)) :
    (-2 : EReal) ≤ twoPoints x + ((-(Matrix.toEuclideanLin !![(1 : ℝ), 1] x 0) : ℝ) : EReal) := by
  have h := weak_duality_matrix twoPoints (fun y ↦ ((-y 0 : ℝ) : EReal)) !![(1 : ℝ), 1] x
    (EuclideanSpace.single 0 (-1))
  have hAz : -Matrix.toEuclideanLin (!![(1 : ℝ), 1]ᵀ) (EuclideanSpace.single 0 (-1)) =
      !₂[1, 1] := by
    ext i
    fin_cases i <;> simp [Matrix.toLpLin_apply]
  have hg : fenchelConj (fun y : EuclideanSpace ℝ (Fin 1) ↦ ((-y 0 : ℝ) : EReal))
      (innerSL ℝ (EuclideanSpace.single 0 (-1))) ≤ 0 := by
    refine iSup_le fun y ↦ ?_
    rw [← EReal.coe_sub]
    simp [EuclideanSpace.inner_single_left]
  have hf : fenchelConj twoPoints
      (innerSL ℝ (-Matrix.toEuclideanLin (!![(1 : ℝ), 1]ᵀ) (EuclideanSpace.single 0 (-1)))) ≤
      2 := by
    rw [hAz]
    refine iSup_le fun y ↦ ?_
    unfold twoPoints
    split_ifs with hy
    · rcases hy with rfl | rfl
      · simp
      · rw [sub_zero, innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]
        norm_num
        norm_cast
    · simp
  calc (-2 : EReal) = -0 - 2 := by norm_num
    _ ≤ _ := EReal.sub_le_sub (EReal.neg_le_neg_iff.mpr hg) hf
    _ ≤ _ := h

/-- The bound `-2` of the previous example is attained at `x = (1, 1)`. -/
example : twoPoints !₂[1, 1] +
    ((-(Matrix.toEuclideanLin !![(1 : ℝ), 1] !₂[1, 1] 0) : ℝ) : EReal) = -2 := by
  have hA : Matrix.toEuclideanLin !![(1 : ℝ), 1] !₂[1, 1] 0 = 2 := by
    simp [Matrix.toLpLin_apply]
    norm_num
  rw [hA]
  simp [twoPoints]
  norm_cast

/-- For `f ≡ ⊤` on `ℝ¹` and `g ≡ ⊥` on `ℝ¹`, the conventions decide both sides of
`weak_duality_matrix`: `g* ≡ ⊤` and `f* ≡ ⊥`, so the left side is `⊥ + ⊤ = ⊥`, and the right side is
`⊤ + ⊥ = ⊥`. -/
example (A : Matrix (Fin 1) (Fin 1) ℝ) (x z : EuclideanSpace ℝ (Fin 1)) :
    -fenchelConj (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (⊥ : EReal)) (innerSL ℝ z) -
        fenchelConj (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (⊤ : EReal))
          (innerSL ℝ (-Matrix.toEuclideanLin Aᵀ z)) = ⊥ ∧
      (fun _ ↦ (⊤ : EReal)) x + (fun _ ↦ (⊥ : EReal)) (Matrix.toEuclideanLin A x) = ⊥ := by
  simp [fenchelConj]

end MathlibExt.Analysis.Convex.FenchelDuality

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua

module

public import MathlibExt.Algebra.Homology.FirstQuadrantFirstPageBoundaryCycles

/-!
# The adjacent connecting map on cycles

The snake-lemma formula for the adjacent-column short exact sequence is
evaluated on the canonical middle lift of a source cycle.  Consequently, the
connecting homomorphism is represented by the boundary cycle constructed in
the preceding module.  The subsequent horizontal-cycle, boundary-comparison,
and differential modules complete the untwisting-sign and spectral-object
comparisons.
-/

@[expose] public section

open CategoryTheory Limits

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe v u

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]
  (K : HomologicalComplex₂ C (ComplexShape.down ℕ)
    (ComplexShape.down ℕ))

/-- The adjacent-column connecting homomorphism sends a homology class to the
class represented by its canonical boundary cycle. -/
theorem horizontalFirstPageAdjacentConnectingMap_eq_boundaryCycles
    (p q : ℕ) :
    (horizontalDirectColumnCochain K (p + 1)).homologyπ
        (-((p + 1 : ℕ) : ℤ) - q) ≫
      horizontalFirstPageAdjacentConnectingMap K p q =
    (horizontalDirectColumnCochain K p).liftCycles
        (horizontalFirstPageAdjacentBoundaryCycles K p q)
        (-(p : ℤ) - q + 1) (by simp)
        (horizontalFirstPageAdjacentBoundaryCycles_d K p q) ≫
      (horizontalDirectColumnCochain K p).homologyπ (-(p : ℤ) - q) := by
  let S := horizontalFirstPageAdjacentDirectShortComplex K p
  let hS := horizontalFirstPageAdjacentDirectShortExact K p
  let n : ℤ := -((p + 1 : ℕ) : ℤ) - q
  let j : ℤ := -(p : ℤ) - q
  have hij : (ComplexShape.up ℤ).Rel n j := by
    dsimp [n, j]
    simp only [ComplexShape.up_Rel]
    omega
  let x₃ := S.X₃.iCycles n
  let s : S.X₃.X n ⟶ S.X₂.X n := horizontalFirstPageAdjacentMiddleSection K p q
  let x₂ := x₃ ≫ s
  let x₁ : S.X₃.cycles n ⟶ S.X₁.X j := horizontalFirstPageAdjacentBoundaryCycles K p q
  have hx₂ : x₂ ≫ S.g.f n = x₃ := by
    have hs : s ≫ S.g.f n = 𝟙 _ := horizontalFirstPageAdjacentMiddleSection_g K p q
    dsimp only [x₂]
    rw [Category.assoc, hs, Category.comp_id]
  have hx₁ : x₁ ≫ S.f.f j = x₂ ≫ S.X₂.d n j := by
    dsimp only [x₂]
    rw [Category.assoc]
    exact horizontalFirstPageAdjacentBoundaryCycles_f K p q
  have hx₃ : x₃ ≫ S.X₃.d n j = 0 := S.X₃.iCycles_d n j
  have hδ := hS.δ_eq n j hij x₃ hx₃ x₂ hx₂ x₁ hx₁ (j + 1) (by simp)
  have hlift : S.X₃.liftCycles x₃ j ((ComplexShape.up ℤ).next_eq' hij) hx₃ = 𝟙 _ := by
    apply (cancel_mono (S.X₃.iCycles n)).1
    rw [S.X₃.liftCycles_i, Category.id_comp]
  rw [hlift, Category.id_comp] at hδ
  exact hδ

end HomologicalComplex₂

end

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.AlgebraicTopology.SimplicialObject.CosimplicialCupLeibniz
public import MathlibExt.Algebra.Homology.GradedPairing

/-!
# Alexander–Whitney pairings of alternating coface complexes

The front/back components of a coface-compatible degree pairing assemble into
a signed cochain pairing of the three alternating coface complexes.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicTopology MonoidalCategory

namespace AlgebraicTopology.CosimplicialCup

universe vC uC

set_option backward.isDefEq.respectTransparency.types false in
/-- Assemble a coface-compatible degree pairing into a signed cochain pairing. -/
def awCochainGradedPairing {C : Type uC} [Category.{vC} C] [Preadditive C]
    [MonoidalCategory C] [MonoidalPreadditive C] (A B D : CosimplicialObject C)
    (m : ∀ n, A.obj (SimplexCategory.mk n) ⊗ B.obj (SimplexCategory.mk n) ⟶
      D.obj (SimplexCategory.mk n))
    (hm : ∀ n (i : Fin (n + 2)), (A.δ i ⊗ₘ B.δ i) ≫ m (n + 1) = m n ≫ D.δ i) :
    HomologicalComplex.CochainGradedPairing (AlternatingCofaceMapComplex.obj A)
      (AlternatingCofaceMapComplex.obj B) (AlternatingCofaceMapComplex.obj D) where
  pair p q := AlgebraicTopology.CosimplicialCup.awPair A B D m p q (p + q) rfl
  leibniz p q := by
    have h := AlgebraicTopology.CosimplicialCup.awPair_leibniz A B D m hm p q
    have he (a b n : ℕ) (hab : a + b = n) :
        AlgebraicTopology.CosimplicialCup.awPair A B D m a b (a + b) rfl ≫
          ((AlternatingCofaceMapComplex.obj D).XIsoOfEq hab).hom =
        (A.map (AlgebraicTopology.AlexanderWhitney.frontInclusion a b n hab) ⊗ₘ
          B.map (AlgebraicTopology.AlexanderWhitney.backInclusion a b n hab)) ≫ m n := by
      subst n
      rw [HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom]
      change AlgebraicTopology.CosimplicialCup.awPair A B D m a b (a + b) rfl ≫
        (𝟙 (D.obj (SimplexCategory.mk (a + b)))) = _
      exact Category.comp_id _
    dsimp only [AlternatingCofaceMapComplex.obj]
    rw [CochainComplex.of_d, CochainComplex.of_d, CochainComplex.of_d]
    have hleft := he (p + 1) q (p + q + 1) (by omega)
    have hright := he p (q + 1) (p + q + 1) (by omega)
    let source : C := A.obj (SimplexCategory.mk p) ⊗ B.obj (SimplexCategory.mk q)
    let target : C := D.obj (SimplexCategory.mk (p + q + 1))
    let leftTransport : D.obj (SimplexCategory.mk ((p + 1) + q)) ⟶ target :=
      ((AlternatingCofaceMapComplex.obj D).XIsoOfEq
        (show (p + 1) + q = p + q + 1 by omega)).hom
    let rightTransport : D.obj (SimplexCategory.mk (p + (q + 1))) ⟶ target :=
      ((AlternatingCofaceMapComplex.obj D).XIsoOfEq
        (show p + (q + 1) = p + q + 1 by omega)).hom
    let left : source ⟶ target :=
      (AlternatingCofaceMapComplex.objD A p ⊗ₘ 𝟙 (B.obj (SimplexCategory.mk q))) ≫
        AlgebraicTopology.CosimplicialCup.awPair A B D m (p + 1) q ((p + 1) + q) rfl ≫
          leftTransport
    let right : source ⟶ target :=
      (𝟙 (A.obj (SimplexCategory.mk p)) ⊗ₘ AlternatingCofaceMapComplex.objD B q) ≫
        AlgebraicTopology.CosimplicialCup.awPair A B D m p (q + 1) (p + (q + 1)) rfl ≫
          rightTransport
    change AlgebraicTopology.CosimplicialCup.awPair A B D m p q (p + q) rfl ≫
        AlternatingCofaceMapComplex.objD D (p + q) =
      left + (-1 : ℤ) ^ p • right
    have hh := congrArg
      (fun l : A.obj (SimplexCategory.mk (p + 1)) ⊗ B.obj (SimplexCategory.mk q) ⟶ target =>
        (AlternatingCofaceMapComplex.objD A p ⊗ₘ 𝟙 (B.obj (SimplexCategory.mk q))) ≫ l) hleft
    have hk := congrArg
      (fun r : A.obj (SimplexCategory.mk p) ⊗ B.obj (SimplexCategory.mk (q + 1)) ⟶ target =>
        (-1 : ℤ) ^ p •
          ((𝟙 (A.obj (SimplexCategory.mk p)) ⊗ₘ AlternatingCofaceMapComplex.objD B q) ≫ r)) hright
    exact h.trans (congrArg₂ (fun (l r : source ⟶ target) => l + r) hh hk).symm

end AlgebraicTopology.CosimplicialCup

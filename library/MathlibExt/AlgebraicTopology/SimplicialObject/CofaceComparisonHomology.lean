/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SimplicialObject.CosimplicialCupAssociativity
public import MathlibExt.Algebra.Category.Grp.MonoidalPreadditive
public import MathlibExt.Algebra.Homology.GradedPairingHomology
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.CategoryTheory.Monoidal.Limits.Colimits

/-!
# Cohomology naturality of coface-compatible front/back pairings

For cosimplicial abelian groups, a coface-compatible comparison of signed front/back
pairings induces the corresponding natural cohomology pairing. The generic coface and
cup constructions are imported separately from the abelian-group and homology structure.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
universe s
open CategoryTheory CategoryTheory.Limits AlgebraicTopology MonoidalCategory
open scoped TensorProduct
namespace AlgebraicTopology.CosimplicialCup

section Homology

variable {A A' B B' D D' : CosimplicialObject AddCommGrpCat.{s}}

set_option backward.isDefEq.respectTransparency.types false in
/-- Let A,A′,B,B′,D,D′ be cosimplicial abelian groups with coface comparisons a,b,c, and let
m_n and m′_n be degreewise maps. Let p,q ∈ ℕ, and let P and Q be signed cochain pairings of their
alternating complexes whose (p,q) components are given by the front/back formulas from m and m′.
Assume (a_k⊗b_k) ≫ m′_k = m_k ≫ c_k for k = p+q. Then the induced cohomology pairings
satisfy (H^p(Alt(a))⊗H^q(Alt(b))) ≫ Q_H = P_H ≫ H^{p+q}(Alt(c)), as maps
H^p(Alt(A))⊗_ℤH^q(Alt(B)) → H^{p+q}(Alt(D′)). The case where the pairings are given by the
front/back formulas in all bidegrees and the compatibility holds for every n is a special case. -/
theorem pairHomology_cofaceComparison
    (a : CofaceComparison A A') (b : CofaceComparison B B')
    (c : CofaceComparison D D')
    (P : HomologicalComplex.CochainGradedPairing
      (AlternatingCofaceMapComplex.obj A) (AlternatingCofaceMapComplex.obj B)
      (AlternatingCofaceMapComplex.obj D))
    (Q : HomologicalComplex.CochainGradedPairing
      (AlternatingCofaceMapComplex.obj A') (AlternatingCofaceMapComplex.obj B')
      (AlternatingCofaceMapComplex.obj D'))
    (m : ∀ n, A.obj (SimplexCategory.mk n) ⊗ B.obj (SimplexCategory.mk n) ⟶
      D.obj (SimplexCategory.mk n))
    (m' : ∀ n, A'.obj (SimplexCategory.mk n) ⊗ B'.obj (SimplexCategory.mk n) ⟶
      D'.obj (SimplexCategory.mk n))
    (p q : ℕ)
    (hP : P.pair p q = awPair A B D m p q (p + q) rfl)
    (hQ : Q.pair p q = awPair A' B' D' m' p q (p + q) rfl)
    (hm : (a.app (p + q) ⊗ₘ b.app (p + q)) ≫ m' (p + q) = m (p + q) ≫ c.app (p + q)) :
    (HomologicalComplex.homologyMap a.alternatingMap p ⊗ₘ
        HomologicalComplex.homologyMap b.alternatingMap q) ≫ Q.pairHomology p q =
      P.pairHomology p q ≫
        HomologicalComplex.homologyMap c.alternatingMap (p + q) := by
  have hloc : (a.app p ⊗ₘ b.app q) ≫ awPair A' B' D' m' p q (p + q) rfl =
      awPair A B D m p q (p + q) rfl ≫ c.app (p + q) := by
    let f := AlexanderWhitney.frontInclusion p q (p + q) rfl
    let g := AlexanderWhitney.backInclusion p q (p + q) rfl
    let : Mono f := inferInstance
    let : Mono g := inferInstance
    have ha := a.naturality_mono f
    have hb := b.naturality_mono g
    unfold awPair
    rw [← Category.assoc, tensorHom_comp_tensorHom, ← ha, ← hb,
      ← tensorHom_comp_tensorHom, Category.assoc, hm, ← Category.assoc]
  have hpair : P.pair p q ≫ c.alternatingMap.f (p + q) =
      (a.alternatingMap.f p ⊗ₘ b.alternatingMap.f q) ≫ Q.pair p q := by
    change P.pair p q ≫ c.app (p + q) = (a.app p ⊗ₘ b.app q) ≫ Q.pair p q
    rw [hP, hQ]
    exact hloc.symm
  have hcyc :
      (HomologicalComplex.cyclesMap a.alternatingMap p ⊗ₘ
          HomologicalComplex.cyclesMap b.alternatingMap q) ≫ Q.pairCycles p q =
        P.pairCycles p q ≫ HomologicalComplex.cyclesMap c.alternatingMap (p + q) := by
    rw [← cancel_mono (HomologicalComplex.iCycles _ (p + q))]
    simp only [Category.assoc]
    rw [Q.pairCycles_i, HomologicalComplex.cyclesMap_i, P.pairCycles_i_assoc]
    rw [MonoidalCategory.tensorHom_comp_tensorHom_assoc, HomologicalComplex.cyclesMap_i,
      HomologicalComplex.cyclesMap_i]
    rw [← MonoidalCategory.tensorHom_comp_tensorHom_assoc, hpair]
  apply HomologicalComplex.tensorHomologyDesc_naturality
    _ ((ComplexShape.up ℕ).prev p) p rfl
    _ ((ComplexShape.up ℕ).prev q) q rfl a.alternatingMap b.alternatingMap
    (P.pairCycles p q ≫ HomologicalComplex.homologyπ _ (p + q))
    (P.boundaries_comp_homologyπ p q)
    (Q.pairCycles p q ≫ HomologicalComplex.homologyπ _ (p + q))
    (Q.boundaries_comp_homologyπ p q)
    (HomologicalComplex.homologyMap c.alternatingMap (p + q))
  rw [reassoc_of% hcyc]
  rw [← HomologicalComplex.homologyπ_naturality c.alternatingMap]
  rw [Category.assoc]

end Homology

end AlgebraicTopology.CosimplicialCup

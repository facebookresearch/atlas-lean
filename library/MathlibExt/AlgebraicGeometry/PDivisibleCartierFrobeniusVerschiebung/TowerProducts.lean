/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.PDivisibleCartierFrobeniusVerschiebung.FiniteProduct
public import MathlibExt.AlgebraicGeometry.PDivisibleCartierFrobeniusVerschiebung.ReverseProduct
public import MathlibExt.AlgebraicGeometry.PDivisibleCartierFrobeniusVerschiebung.TowerMaps

/-!
# Product identities on the original and Frobenius-twisted towers

Let `G` be a `p`-divisible group over the spectrum of a commutative ring of prime
characteristic `p`. Relative Frobenius `F : G ⟶ G⁽ᵖ⁾` and Cartier-normalized Verschiebung
`V : G⁽ᵖ⁾ ⟶ G` satisfy `V ∘ F = [p]` at every level of `G`, and `F ∘ V = [p]` at every
level of the Frobenius pullback `G⁽ᵖ⁾`.
-/

public noncomputable section

namespace MathlibExt.CartierFV

open _root_.AlgebraicGeometry _root_.CategoryTheory Opposite
open MathlibExt.AlgebraicGeometry PDivisibleGroupSchemes PDivisibleCartierTowerModels
open PDivisibleCartierFrobeniusVerschiebung PDivisibleCartierGroupMaps PDivisibleBaseChangeModels
open FiniteLocallyFreeCommAffineGroupSchemeCat
open scoped CategoryTheory.MonObj CategoryTheory.Obj

variable (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] [CharP R p]

private theorem productAlong (f : Spec (.of R) ⟶ Spec (.of R))
    (hf : f = Spec.map (CommRingCat.ofHom (frobenius R p)))
    (F : 𝟭 (Groups R) ⟶ pullGroups R R f) (V : pullGroups R R f ⟶ 𝟭 (Groups R))
    (hF : RelativeOver p f F) (hV : ∀ X : Groups R, (cartierDualFunctor R).map (V.app X).op =
      F.app (cartierDual R X) ≫ (changeAlong (frobenius R p) f hf).hom.app (op X)) (X : Groups R) :
    ((F ≫ V).app X).hom.hom.hom.hom = (𝟙 X.obj.obj.X) ^ p := by
  subst f
  exact finiteProduct p (frobenius R p) (fun _ => rfl) F V hF hV X

private theorem firstFinite (X : Groups R) :
    (((finiteFrobenius p R) ≫ (finiteVerschiebung p R)).app X).hom.hom.hom.hom =
      (𝟙 X.obj.obj.X) ^ p := by
  apply productAlong p R (frobBase p R) (base_eq_spec (p := p) (R := R)) (finiteFrobenius p R)
    (finiteVerschiebung p R) _ (dual_verschiebung p R) X
  intro H
  exact (congrArg (fun z => Over.Hom.left z ≫ _) (finiteFrobenius_underlying p R H)).trans
    (relativeNat_fst p (primeFieldBase p R) H.obj.obj.X)

variable (G : PDivisibleGroup (Spec (.of R)) p)

/-- The first product is multiplication by `p` on each original level. -/
theorem firstLevel (n : ℕ) :
    (relativeNat p (primeFieldBase p R)).app (G.levels.obj n) ≫
        (towerVerschiebung p R G).levels.app n =
      multiply (Spec (.of R)) (G.levels.obj n) p := by
  let X := finiteLevel p R G n
  let v := ((finiteVerschiebung p R).app X).hom.hom.hom.hom
  exact (congrArg (· ≫ v) (finiteFrobenius_underlying p R X).symm).trans (firstFinite p R X)

/-- The opposite composite is multiplication by `p` on each twisted level. -/
theorem secondLevel (n : ℕ) :
    (towerVerschiebung p R G).levels.app n ≫
        (relativeNat p (primeFieldBase p R)).app (G.levels.obj n) =
      multiply (Spec (.of R)) ((baseChange G (frobBase p R)).group.levels.obj n) p := by
  let P := Over.pullback (frobBase p R)
  let X := G.levels.obj n
  exact (reverse_relative p (primeFieldBase p R) X ((towerVerschiebung p R G).levels.app n)).trans
    ((congrArg P.map (firstLevel p R G n)).trans (map_multiply (frobBase p R) (X := X) p))

end MathlibExt.CartierFV

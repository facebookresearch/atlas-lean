/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.PDivisibleCartierFrobeniusVerschiebung.Transpose

/-!
# Cartier-normalized tower morphisms

For a `p`-divisible group `G` over a commutative ring of prime characteristic `p`, the
finite Verschiebung maps give a tower map `G⁽ᵖ⁾ ⟶ G`. Given a Cartier dual tower `DG`, its
Frobenius pullback is a dual tower of `G⁽ᵖ⁾`, and relative Frobenius on `DG` is the Cartier
dual of the Verschiebung tower map under these level identifications.
-/

@[expose] public noncomputable section

namespace MathlibExt.CartierFV

open _root_.AlgebraicGeometry _root_.CategoryTheory Opposite
open MathlibExt.AlgebraicGeometry PDivisibleGroupSchemes PDivisibleCartierTowerModels
open PDivisibleCartierFrobeniusVerschiebung PDivisibleCartierGroupMaps PDivisibleBaseChangeModels
open FiniteLocallyFreeCommAffineGroupSchemeCat

variable (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] [CharP R p]
    (G : PDivisibleGroup (Spec (.of R)) p)

/-- The tower obtained by pulling the chosen Cartier dual tower along base Frobenius. -/
def dualTwist (DG : CartierDualTower p R G) :
    CartierDualTower p R (baseChange G (frobBase p R)).group :=
  pullDualTower (frobBase p R) G DG (frobeniusDualChange (p := p) (R := R))

/-- The finite Verschiebungen assemble to a morphism on the actual tower. -/
def towerVerschiebung : PDivisibleGroupMaps.Hom p (baseChange G (frobBase p R)).group G where
  levels := {
    app := fun n => (finiteForget R).map ((finiteVerschiebung p R).app (finiteLevel p R G n))
    naturality := fun n m i => by
      have h := (finiteVerschiebung p R).naturality (finiteInclusion (G := G) n m i.le)
      have h' := congrArg (finiteForget R).map h
      rw [Functor.map_comp, Functor.map_comp] at h'
      exact h' }
  group n := ((finiteVerschiebung p R).app (finiteLevel p R G n)).hom.hom.hom.isMonHom_hom

private theorem square_normalized {C : Type*} [Category C] (P : C ⥤ C) (D : Cᵒᵖ ⥤ C)
    (F : 𝟭 C ⟶ P) {A X : C} (u : A ⟶ D.obj (op X)) (v : P.obj X ⟶ X)
    (e : P.obj (D.obj (op X)) ⟶ D.obj (op (P.obj X))) (h : D.map v.op = F.app _ ≫ e) :
    F.app A ≫ (P.map u ≫ e) = u ≫ D.map v.op := by
  rw [h, ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ e) (F.naturality u).symm

/-- Relative Frobenius of the chosen dual tower realizes the Cartier dual of Verschiebung. -/
def dualTowerVerschiebung (DG : CartierDualTower p R G) :
    DualHom p R (towerVerschiebung p R G) (dualTwist p R G DG) DG where
  hom := towerFrobenius p (primeFieldBase p R) DG.group
  finite n := by
    have h := square_normalized (frobPull p R) (cartierDualFunctor R) (finiteFrobenius p R)
      (DG.finiteIso n).hom ((finiteVerschiebung p R).app (finiteLevel p R G n)) _
      (dual_verschiebung p R (finiteLevel p R G n))
    have hF : finiteMap p R (towerFrobenius p (primeFieldBase p R) DG.group) n =
        (finiteFrobenius p R).app (finiteLevel p R DG.group n) := by
      apply ObjectProperty.hom_ext
      apply ObjectProperty.hom_ext
      apply Grp.hom_ext
      exact (Category.comp_id _).symm.trans ((towerFrobenius_source p (primeFieldBase p R)
        DG.group n).trans ((relativeNat_level p (primeFieldBase p R) DG.group n).symm.trans
          (finiteFrobenius_underlying p R (finiteLevel p R DG.group n)).symm))
    exact (congrArg (fun t => t ≫ ((dualTwist p R G DG).finiteIso n).hom) hF).trans h

end MathlibExt.CartierFV

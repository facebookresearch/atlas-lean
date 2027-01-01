/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.PDivisibleCartierFrobeniusVerschiebung.FiniteChange
public import MathlibExt.AlgebraicGeometry.PDivisibleCartierFrobeniusVerschiebung.Twist
public import MathlibExt.AlgebraicGeometry.PDivisibleCartierGroupMaps

/-!
# Pulling back a Cartier dual tower along Frobenius

Let `G` be a `p`-divisible group over an affine base, with a chosen Cartier dual tower `DG`.
Along a map of affine bases with a natural Cartier duality comparison, the pullback of `DG`
is a dual tower for the pullback of `G`, compatibly with inclusions and divisions. For a base
ring of prime characteristic `p`, this comparison specializes to pullback along Frobenius.
-/

@[expose] public noncomputable section

namespace MathlibExt.CartierFV

open _root_.AlgebraicGeometry _root_.CategoryTheory Opposite
open MathlibExt.AlgebraicGeometry PDivisibleGroupSchemes PDivisibleCartierTowerModels
open PDivisibleCartierFrobeniusVerschiebung PDivisibleCartierGroupMaps PDivisibleBaseChangeModels
open FiniteLocallyFreeCommAffineGroupSchemeCat FrobeniusGeometry

variable {p : ℕ} [Fact p.Prime] {R S : Type} [CommRing R] [CommRing S]
    (f : Spec (.of S) ⟶ Spec (.of R)) (G : PDivisibleGroup (Spec (.of R)) p)

private theorem division_pull (n m : ℕ) (h : n ≤ m) :
    (pullGroups R S f).map (finiteDivisionBetween (G := G) n m h) =
      finiteDivisionBetween (G := (baseChange G f).group) n m h := by
  apply ObjectProperty.hom_ext
  apply ObjectProperty.hom_ext
  apply Grp.hom_ext
  exact (Over.pullback f).map_comp _ _

private theorem transportSquare {C D : Type*} [Category C] [Category D]
    (P : C ⥤ D) (U : Cᵒᵖ ⥤ C) (V : Dᵒᵖ ⥤ D) (e : U ⋙ P ≅ P.op ⋙ V)
    {X Y A B : C} (i : A ⟶ B) (q : Y ⟶ X) (u : A ≅ U.obj (op X)) (v : B ≅ U.obj (op Y))
    (h : i ≫ v.hom = u.hom ≫ U.map q.op) :
    P.map i ≫ (P.mapIso v ≪≫ e.app (op Y)).hom =
      (P.mapIso u ≪≫ e.app (op X)).hom ≫ V.map (P.map q).op := by
  have w : P.map (U.map q.op) ≫ e.hom.app (op Y) = e.hom.app (op X) ≫ V.map (P.map q).op :=
    e.hom.naturality q.op
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Category.assoc]
  rw [← Category.assoc, ← P.map_comp, h, P.map_comp, Category.assoc, w]

/-- Pullback of a chosen Cartier dual tower, with level identifications induced by
base change of the original identifications. -/
def pullDualTower (DG : CartierDualTower p R G)
    (e : cartierDualFunctor R ⋙ pullGroups R S f ≅ (pullGroups R S f).op ⋙ cartierDualFunctor S) :
    CartierDualTower p S (baseChange G f).group where
  group := (baseChange DG.group f).group
  finiteIso n := (pullGroups R S f).mapIso (DG.finiteIso n) ≪≫ e.app (op (finiteLevel p R G n))
  inclusions n m h := by
    have w := transportSquare (pullGroups R S f) _ _ e (finiteInclusion (G := DG.group) n m h)
      (finiteDivisionBetween (G := G) n m h) (DG.finiteIso n) (DG.finiteIso m) (DG.inclusions n m h)
    rw [division_pull] at w
    exact w
  divisions n m := by
    exact transportSquare (pullGroups R S f) _ _ e (finiteDivision (G := DG.group) n m)
      (finiteInclusion (G := G) m (n + m) (Nat.le_add_left m n))
      (DG.finiteIso (n + m)) (DG.finiteIso m) (DG.divisions n m)

/-- On an affine scheme the absolute Frobenius is induced by the ring Frobenius. -/
theorem affine_absolute [CharP R p] (h : IsInCharacteristic (Spec (.of R)) p) :
    absoluteFrobenius (Spec (.of R)) p h = Spec.map (CommRingCat.ofHom (frobenius R p)) := by
  apply ext_to_Spec
  change (Scheme.ΓSpecIso (.of R)).inv ≫ (absoluteFrobenius (Spec (.of R)) p h).appTop =
    (Scheme.ΓSpecIso (.of R)).inv ≫ (Spec.map (CommRingCat.ofHom (frobenius R p))).appTop
  rw [← Scheme.ΓSpecIso_inv_naturality]
  ext r
  exact (absoluteFrobenius_app_apply _ _ _ _ _).trans
    ((map_pow (Scheme.ΓSpecIso (.of R)).inv.hom r p).symm)

variable [CharP R p]

/-- Use the affine-ring comparison for a base morphism identified with a spectrum map. -/
def changeAlong (σ : R →+* R) (f : Spec (.of R) ⟶ Spec (.of R))
    (hf : f = Spec.map (CommRingCat.ofHom σ)) :
    cartierDualFunctor R ⋙ pullGroups R R f ≅ (pullGroups R R f).op ⋙ cartierDualFunctor R := by
  subst f
  exact @finiteDualChange R R _ _ σ.toAlgebra

/-- The base Frobenius on an affine scheme is the spectrum of the Frobenius endomorphism. -/
theorem base_eq_spec : frobeniusBase p (primeFieldBase p R) =
    Spec.map (CommRingCat.ofHom (frobenius R p)) :=
  (primeFieldFrobenius_left p _).trans (affine_absolute _)

/-- The Cartier-dual level comparison specialized to the absolute Frobenius of the base. -/
def frobeniusDualChange : let f := frobeniusBase p (primeFieldBase p R)
    cartierDualFunctor R ⋙ pullGroups R R f ≅ (pullGroups R R f).op ⋙ cartierDualFunctor R :=
  changeAlong (frobenius R p) _ (base_eq_spec (p := p) (R := R))

end MathlibExt.CartierFV

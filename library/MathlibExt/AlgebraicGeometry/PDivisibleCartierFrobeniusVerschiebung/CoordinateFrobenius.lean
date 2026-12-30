/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.PDivisibleCartierFrobeniusVerschiebung.SpecProjection
public import MathlibExt.AlgebraicGeometry.PDivisibleCartierFrobeniusVerschiebung.HopfProducts
public import MathlibExt.AlgebraicGeometry.PDivisibleCartierFrobeniusVerschiebung.TowerChange
public import MathlibExt.AlgebraicGeometry.PDivisibleCartierFrobeniusVerschiebung.Transport
import Mathlib.Algebra.CharP.Algebra

/-!
# Relative Frobenius on the generators of an affine scalar extension

Let `R` be a commutative ring of prime characteristic `p` and `σ` an endomorphism of `R`.
Suppose a natural map from each finite locally free commutative group scheme to its `σ`-pullback
projects to absolute Frobenius. For every finite projective bicommutative Hopf algebra `A`
over `R`, the induced coordinate map sends `1 ⊗ a` to `a ^ p`.
-/

public noncomputable section

namespace MathlibExt.CartierFV

open _root_.AlgebraicGeometry _root_.CategoryTheory _root_.CategoryTheory.Limits Opposite
open FiniteLocallyFreeBicommutativeHopfAlgCat
open finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
open MathlibExt.AlgebraicGeometry.FrobeniusGeometry

variable {R : Type} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]

/-- Pullback along the spectrum of the indicated ring endomorphism. -/
abbrev endPull (σ : R →+* R) := pullGroups R R (Spec.map (CommRingCat.ofHom σ))
/-- Extension of Hopf algebras along the indicated, possibly noninvertible, endomorphism. -/
abbrev endExtend (σ : R →+* R) := @extendHopf R R _ _ σ.toAlgebra
/-- The pullback comparison using the specified endomorphism as the scalar action. -/
abbrev endRealized (σ : R →+* R) := @realizedChange R R _ _ σ.toAlgebra

/-- The projection condition characterizing the relative Frobenius of a finite group scheme. -/
@[expose] def RelativeOver (f : Spec (.of R) ⟶ Spec (.of R))
    (F : 𝟭 (Groups R) ⟶ pullGroups R R f) : Prop :=
  ∀ X : Groups R, (F.app X).hom.hom.hom.hom.left ≫ pullback.fst X.obj.obj.X.hom f =
    absoluteFrobenius X.obj.obj.X.left p (isInCharacteristic_of_over X.obj.obj.X)

private theorem cancelProjection {C : Type*} [Category C] {X A L M : C} (i : X ≅ A) (v : X ⟶ L)
    (π : L ⟶ X) (f : A ⟶ M) (j : M ⟶ A) (u : X ⟶ X) (s : A ⟶ A)
    (hp : i.hom ≫ f ≫ j = v ≫ π ≫ i.hom) (hv : v ≫ π = u) (hs : u ≫ i.hom = i.hom ≫ s) :
    f ≫ j = s := by
  apply (cancel_epi i.hom).mp
  rw [hp, ← Category.assoc, hv, hs]

/-- On the original coordinate algebra, the map obtained from the geometric relative Frobenius
raises coordinates to their `p`-th powers. -/
theorem coordF_power (σ : R →+* R) (F : 𝟭 (Groups R) ⟶ endPull σ)
    (hF : RelativeOver p (Spec.map (CommRingCat.ofHom σ)) F) (A : Hopf R) (a : A) :
    toBialgHom (coordF (geom R).functor (endExtend σ) (endPull σ) (endRealized σ) F A)
      (coordinateInclusion σ A a) = a ^ p := by
  let E := (geom R).functor
  let t := endRealized σ
  let g := coordF E (endExtend σ) (endPull σ) t F A
  let X := E.obj (op A)
  have hw : E.map g.op ≫ t.hom.app (op A) = F.app X := by
    rw [show E.map g.op = _ from coordF_eq E _ _ t F A, Category.assoc, t.inv_hom_id_app]
    exact Category.comp_id _
  let i := (Grp.forget _ ⋙ Over.forget _).mapIso ((functorCompιIso R).app (op A))
  have hp := @realized_fst R R _ _ σ.toAlgebra A A g (F.app X) hw
  have hA : CharP A p := charP_of_injective_algebraMap (Bialgebra.algebraMap_injective (R := R) A) p
  let hX := isInCharacteristic_of_over X.obj.obj.X (p := p)
  let hSpec := isInCharacteristic_of_over (groupSpec R A).X (p := p)
  have he := cancelProjection i (F.app X).hom.hom.hom.hom.left _
    (Spec.map (CommRingCat.ofHom (toBialgHom g).toAlgHom.toRingHom))
    (Spec.map (CommRingCat.ofHom (coordinateInclusion σ A))) _ _ hp (hF X)
    (absoluteFrobenius_naturality p hX hSpec i.hom)
  have ha := he.trans (@affine_absolute p _ A _ hA hSpec)
  let v := CommRingCat.ofHom (toBialgHom g).toAlgHom.toRingHom
  let j := CommRingCat.ofHom (coordinateInclusion σ A)
  have hr := Spec.map_injective ((Spec.map_comp j v).trans ha)
  exact congrArg (fun m : CommRingCat.of A ⟶ CommRingCat.of A => m.hom a) hr

end MathlibExt.CartierFV

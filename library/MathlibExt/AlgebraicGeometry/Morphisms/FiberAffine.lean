/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation

/-!
# Fibres of morphisms of schemes: affine and local identifications

For a morphism of schemes `f : X ⟶ Y` and a point `y` of `Y`, Mathlib's `Scheme.Hom.fiber f y` is
the pullback of `f` along `Spec κ(y) ⟶ Y`. This file records how fibres behave under the
reductions used to check a property of `f` at a point of `X` on affine opens, without any
smoothness, unramifiedness or étaleness hypothesis.

* For a pullback square `fst : P ⟶ X`, `snd : P ⟶ Y`, `f : X ⟶ Z`, `g : Y ⟶ Z` with `g` an open
  immersion (for instance the restriction of `f` to the preimage of an open of `Z`), the induced
  morphism from the fibre of `snd` at `y` to the fibre of `f` at `g y` is an isomorphism,
  compatible with the inclusions of the fibres.
* For an open immersion `i : U ⟶ X`, the fibre of `i ≫ f` at `y` is an open subscheme of the
  fibre of `f` at `y`, compatibly with the structure morphisms to `Spec κ(y)` and the inclusions.
* For a ring map `R → S` and a prime `p` of `R`, Mathlib identifies the fibre of
  `Spec S ⟶ Spec R` at `p` with `Spec (κ(p) ⊗[R] S)`. Under this identification, a point of the
  fibre over a prime `q` of `S` is a prime `Q` of `κ(p) ⊗[R] S` with `Q ∩ S = q`, and the local
  ring of the fibre there is the localization of `κ(p) ⊗[R] S` at `Q`.

## Main results

* `AlgebraicGeometry.isIso_fiberMap_of_isPullback`: fibres along a pullback by an open immersion.
* `AlgebraicGeometry.Spec.comap_includeRight_fiberToSpecResidueFieldIso`: the point of
  `Spec (κ(p) ⊗[R] S)` attached to a point of the fibre of `Spec S ⟶ Spec R` lies over the same
  prime of `S`.
* `AlgebraicGeometry.Spec.fiberStalkIso`: the local ring of that fibre at a point is the
  localization of `κ(p) ⊗[R] S` at the corresponding prime.
-/

@[expose] public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry

-- The structure morphism of a fibre of a morphism locally of finite presentation is locally of
-- finite presentation.
instance locallyOfFinitePresentation_fiberToSpecResidueField {X Y : Scheme.{u}} (f : X ⟶ Y)
    [LocallyOfFinitePresentation f] (y : Y) :
    LocallyOfFinitePresentation (f.fiberToSpecResidueField y) :=
  inferInstanceAs (LocallyOfFinitePresentation (pullback.snd _ _))

-- The morphism of affine schemes of a ring map of finite presentation is locally of finite
-- presentation.
instance locallyOfFinitePresentation_specMap (A B : Type u) [CommRing A] [CommRing B]
    [Algebra A B] [Algebra.FinitePresentation A B] :
    LocallyOfFinitePresentation (Spec.map (CommRingCat.ofHom (algebraMap A B))) :=
  HasRingHomProperty.Spec_iff.mpr (RingHom.finitePresentation_algebraMap.mpr inferInstance)

section Pullback

variable {P X Y Z : Scheme.{u}} {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}

/-- **Fibres along a pullback by an open immersion.** For a pullback square of schemes
`fst : P ⟶ X`, `snd : P ⟶ Y`, `f : X ⟶ Z`, `g : Y ⟶ Z` with `g` an open immersion, and a point
`y` of `Y`, the induced morphism from the fibre of `snd` at `y` to the fibre of `f` at `g y` is an
isomorphism. It lies over the isomorphism `Spec κ(y) ≅ Spec κ(g y)` (Mathlib's
`isPullback_fiberToSpecResidueField_of_isPullback`). -/
theorem isIso_fiberMap_of_isPullback (h : IsPullback fst snd f g) [IsOpenImmersion g] (y : Y) :
    IsIso (pullback.map snd (Y.fromSpecResidueField y) f (Z.fromSpecResidueField (g y)) fst
      (Spec.map (g.residueFieldMap y)) g h.w.symm (by simp)) :=
  (isPullback_fiberToSpecResidueField_of_isPullback h y).isIso_fst_of_isIso

-- The morphism of fibres along a pullback square, as in `isIso_fiberMap_of_isPullback`, is
-- compatible with the inclusions of the fibres.
theorem fiberι_fiberMap_apply (h : IsPullback fst snd f g) (y : Y) (z : snd.fiber y) :
    f.fiberι (g y) (pullback.map snd (Y.fromSpecResidueField y) f (Z.fromSpecResidueField (g y))
      fst (Spec.map (g.residueFieldMap y)) g h.w.symm (by simp) z) = fst (snd.fiberι y z) :=
  congrArg (fun φ : snd.fiber y ⟶ X => φ z) (pullback.lift_fst _ _ _)

end Pullback

section Source

variable {U X Y : Scheme.{u}} (i : U ⟶ X) (f : X ⟶ Y) (y : Y)

-- Fibres of a restriction to an open of the source. For a morphism `i : U ⟶ X` (an open
-- immersion in the intended use, when the induced morphism of fibres is an open immersion by
-- instance inference), a morphism `f : X ⟶ Y` and a point `y` of `Y`, the induced morphism from the
-- fibre of `i ≫ f` at `y` to the fibre of `f` at `y` lies over `Spec κ(y)`.
theorem fiberMap_comp_fiberToSpecResidueField :
    pullback.map (i ≫ f) (Y.fromSpecResidueField y) f (Y.fromSpecResidueField y) i (𝟙 _) (𝟙 _)
      (by simp) (by simp) ≫ f.fiberToSpecResidueField y =
      (i ≫ f).fiberToSpecResidueField y := by
  simp [Scheme.Hom.fiberToSpecResidueField]

-- The morphism of fibres of `fiberMap_comp_fiberToSpecResidueField` is compatible with the
-- inclusions of the fibres.
theorem fiberι_fiberMap_comp_apply (z : (i ≫ f).fiber y) :
    f.fiberι y (pullback.map (i ≫ f) (Y.fromSpecResidueField y) f (Y.fromSpecResidueField y) i
      (𝟙 _) (𝟙 _) (by simp) (by simp) z) = i ((i ≫ f).fiberι y z) :=
  congrArg (fun φ : (i ≫ f).fiber y ⟶ X => φ z) (pullback.lift_fst _ _ _)

end Source

section Affine

-- A composite of isomorphisms of pullbacks followed by a projection, in the shape of Mathlib's
-- identification `Spec.fiberToSpecResidueFieldIso`.
private theorem pullbackSymmetry_trans_congrHom_trans_map_hom_comp {X Y Z W K : Scheme.{u}}
    (f : X ⟶ Z) (F : Y ⟶ Z) (a : Y ⟶ W) (b : W ⟶ Z) (hF : F = a ≫ b) (e : pullback b f ≅ K)
    (inc : K ⟶ X) (he : e.hom ≫ inc = pullback.snd b f)
    {_ : IsIso (pullback.map (a ≫ b) f b f a (𝟙 X) (𝟙 Z) (Category.comp_id _)
      ((Category.comp_id _).trans (Category.id_comp _).symm))} :
    (pullbackSymmetry f F ≪≫ pullback.congrHom hF rfl ≪≫
      asIso (pullback.map (a ≫ b) f b f a (𝟙 X) (𝟙 Z) (Category.comp_id _)
        ((Category.comp_id _).trans (Category.id_comp _).symm)) ≪≫ e).hom ≫ inc =
      pullback.fst f F := by
  subst hF
  simp [he]

variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]

-- The identification of a fibre of `Spec S ⟶ Spec R` with `Spec (κ(p) ⊗[R] S)` over
-- `Spec S`. Let `R → S` be a ring map and `p` a prime of `R`. Mathlib's identification
-- `Spec.fiberToSpecResidueFieldIso` of the fibre of `Spec S ⟶ Spec R` at `p` with
-- `Spec (κ(p) ⊗[R] S)`, followed by the morphism `Spec (κ(p) ⊗[R] S) ⟶ Spec S` induced by
-- `S → κ(p) ⊗[R] S`, is the inclusion of the fibre.
theorem Spec.fiberToSpecResidueFieldIso_hom_left_specMap_includeRight (p : PrimeSpectrum R) :
    (Spec.fiberToSpecResidueFieldIso R S p).hom.left ≫
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight :
        S →ₐ[R] p.asIdeal.Fiber S).toRingHom) =
      (Spec.map (CommRingCat.ofHom (algebraMap R S))).fiberι p := by
  dsimp only [Spec.fiberToSpecResidueFieldIso, Arrow.isoMk', Arrow.isoMk, Comma.isoMk,
    Arrow.Hom.left]
  exact pullbackSymmetry_trans_congrHom_trans_map_hom_comp
    (Spec.map (CommRingCat.ofHom (algebraMap R S))) ((Spec (.of R)).fromSpecResidueField p)
    (Spec.map (Scheme.Spec.residueFieldIso (.of R) p).inv)
    (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField)))
    (Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField (.of R) p).symm
    (pullbackSpecIso R p.asIdeal.ResidueField S)
    (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight :
      S →ₐ[R] p.asIdeal.Fiber S).toRingHom))
    (pullbackSpecIso_hom_snd R p.asIdeal.ResidueField S)

/-- **Points of a fibre of `Spec S ⟶ Spec R`.** Let `R → S` be a ring map and `p` a prime of `R`.
Under Mathlib's identification `Spec.fiberToSpecResidueFieldIso` of the fibre of
`Spec S ⟶ Spec R` at `p` with `Spec (κ(p) ⊗[R] S)`, a point `z` of the fibre corresponds to a
prime `Q` of `κ(p) ⊗[R] S` whose preimage under `S → κ(p) ⊗[R] S` is the prime of `S` given by
the image of `z` in `Spec S`. -/
theorem Spec.comap_includeRight_fiberToSpecResidueFieldIso (p : PrimeSpectrum R)
    (z : (Spec.map (CommRingCat.ofHom (algebraMap R S))).fiber p) :
    ((Spec.fiberToSpecResidueFieldIso R S p).hom.left z).asIdeal.comap
        (Algebra.TensorProduct.includeRight : S →ₐ[R] p.asIdeal.Fiber S).toRingHom =
      ((Spec.map (CommRingCat.ofHom (algebraMap R S))).fiberι p z).asIdeal :=
  congrArg (fun φ : (Spec.map (CommRingCat.ofHom (algebraMap R S))).fiber p ⟶
    Spec (CommRingCat.of S) => (φ z).asIdeal)
    (Spec.fiberToSpecResidueFieldIso_hom_left_specMap_includeRight R S p)

/-- **Local rings of a fibre of `Spec S ⟶ Spec R`.** Let `R → S` be a ring map and `p` a prime of
`R`. The local ring of the fibre of `Spec S ⟶ Spec R` at `p` at a point `z` is isomorphic to the
localization of `κ(p) ⊗[R] S` at the prime corresponding to `z` under
`Spec.fiberToSpecResidueFieldIso` (see `Spec.comap_includeRight_fiberToSpecResidueFieldIso`). -/
noncomputable def Spec.fiberStalkIso (p : PrimeSpectrum R)
    (z : (Spec.map (CommRingCat.ofHom (algebraMap R S))).fiber p) :
    ((Spec.map (CommRingCat.ofHom (algebraMap R S))).fiber p).presheaf.stalk z ≅
      CommRingCat.of (@Localization.AtPrime (p.asIdeal.Fiber S) _
        ((Spec.fiberToSpecResidueFieldIso R S p).hom.left z).asIdeal
        ((Spec.fiberToSpecResidueFieldIso R S p).hom.left z).isPrime) :=
  (asIso (((Arrow.leftFunc.mapIso (Spec.fiberToSpecResidueFieldIso R S p)).hom).stalkMap
    z)).symm ≪≫ Spec.stalkIso _ _

end Affine

end AlgebraicGeometry

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.ProEtaleVanishing.AffineCovers
public import MathlibExt.AlgebraicGeometry.ProEtaleVanishing.EtaleNeighborhoods
public import MathlibExt.AlgebraicGeometry.ProEtaleVanishing.WeaklyEtaleLocal

/-!
# Henselisations as objects of the pro-étale site

For an affine object `V` of the pro-étale site and a map from its ring of functions to a field `Ω`,
the spectrum of the colimit of the étale neighbourhoods is an affine object over `V`, and it is the
limit of the étale neighbourhoods.
-/

set_option backward.isDefEq.respectTransparency.types false

@[expose] public section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme

namespace MathlibExt.AlgebraicGeometry.ProEtaleVanishing

-- An algebra map between étale algebras is flat.
theorem flat_of_etale {R A B : Type u} [CommRing R] [CommRing A] [CommRing B] [Algebra R A]
    [Algebra R B] [Algebra.Etale R A] [Algebra.Etale R B] (φ : A →ₐ[R] B) :
    φ.toRingHom.Flat := by
  let _ : Algebra A B := φ.toRingHom.toAlgebra
  have : IsScalarTower R A B :=
    IsScalarTower.of_algebraMap_eq' (RingHom.ext fun r ↦ (φ.commutes r).symm)
  have : Algebra.Etale A B := .of_restrictScalars R _ _
  exact (inferInstance : Module.Flat A B)

theorem weaklyEtale_toAlgebra {R A : Type u} [CommRing R] [CommRing A] [i : Algebra R A]
    [h : Algebra.WeaklyEtale R A] : @Algebra.WeaklyEtale R A _ _ (algebraMap R A).toAlgebra := by
  have h1 : (algebraMap R A).toAlgebra = i := Algebra.algebra_ext _ _ fun _ ↦ rfl
  rw [h1]
  exact h

variable {X : Scheme.{u}} (V : X.ProEt)

-- The ring of functions of an object of the pro-étale site.
abbrev functions : CommRingCat.{u} := Γ((toScheme X).obj V, ⊤)

variable (hV : IsAffine V.left)

-- The morphism to an affine object given by a ring map.
noncomputable def specTo {B : CommRingCat.{u}} (φ : functions V ⟶ B) :
    Spec B ⟶ (toScheme X).obj V :=
  have : IsAffine ((toScheme X).obj V) := hV
  Spec.map φ ≫ ((toScheme X).obj V).isoSpec.inv

theorem specTo_comp {B B' : CommRingCat.{u}} (φ : functions V ⟶ B) (ψ : B ⟶ B') :
    Spec.map ψ ≫ specTo V hV φ = specTo V hV (φ ≫ ψ) := by
  rw [specTo, specTo, Spec.map_comp, Category.assoc]

theorem weaklyEtale_specTo (B : Type u) [CommRing B] [Algebra (functions V) B]
    [Algebra.WeaklyEtale (functions V) B] :
    WeaklyEtale (specTo V hV (CommRingCat.ofHom (algebraMap (functions V) B))) := by
  have : IsAffine ((toScheme X).obj V) := hV
  rw [specTo, MorphismProperty.cancel_right_of_respectsIso @WeaklyEtale, weaklyEtale_SpecMap_iff]
  infer_instance

theorem etale_specTo (B : Type u) [CommRing B] [Algebra (functions V) B]
    [Algebra.Etale (functions V) B] :
    Etale (specTo V hV (CommRingCat.ofHom (algebraMap (functions V) B))) := by
  have : IsAffine ((toScheme X).obj V) := hV
  rw [specTo, MorphismProperty.cancel_right_of_respectsIso @Etale,
    HasRingHomProperty.Spec_iff (P := @Etale)]
  exact (RingHom.etale_algebraMap (R := functions V) (S := B)).2 inferInstance

-- The spectrum of a weakly étale algebra over the functions of an affine object, as an object.
noncomputable def specObj (B : Type u) [CommRing B] [Algebra (functions V) B]
    (hB : Algebra.WeaklyEtale (functions V) B) : X.ProEt :=
  overObj V (specTo V hV (CommRingCat.ofHom (algebraMap (functions V) B)))
    (weaklyEtale_specTo V hV B)

-- The structure morphism of `specObj`.
noncomputable def specι (B : Type u) [CommRing B] [Algebra (functions V) B]
    (hB : Algebra.WeaklyEtale (functions V) B) : specObj V hV B hB ⟶ V :=
  overι V _ _

-- The morphism of objects given by an algebra map.
noncomputable def specMap {B B' : Type u} [CommRing B] [Algebra (functions V) B] [CommRing B']
    [Algebra (functions V) B'] (hB : Algebra.WeaklyEtale (functions V) B)
    (hB' : Algebra.WeaklyEtale (functions V) B') (a : B →ₐ[functions V] B') :
    specObj V hV B' hB' ⟶ specObj V hV B hB :=
  overMap V _ _ _ _ (Spec.map (CommRingCat.ofHom a.toRingHom)) (by
    rw [specTo_comp]
    congr 1
    ext x
    exact a.commutes x)

theorem toScheme_specMap {B B' : Type u} [CommRing B] [Algebra (functions V) B] [CommRing B']
    [Algebra (functions V) B'] (hB : Algebra.WeaklyEtale (functions V) B)
    (hB' : Algebra.WeaklyEtale (functions V) B') (a : B →ₐ[functions V] B') :
    (toScheme X).map (specMap V hV hB hB' a) = Spec.map (CommRingCat.ofHom a.toRingHom) := rfl

theorem specMap_ι {B B' : Type u} [CommRing B] [Algebra (functions V) B] [CommRing B']
    [Algebra (functions V) B'] (hB : Algebra.WeaklyEtale (functions V) B)
    (hB' : Algebra.WeaklyEtale (functions V) B') (a : B →ₐ[functions V] B') :
    specMap V hV hB hB' a ≫ specι V hV B hB = specι V hV B' hB' := by
  apply (toScheme X).map_injective
  rw [Functor.map_comp]
  change Spec.map (CommRingCat.ofHom a.toRingHom) ≫ specTo V hV _ = specTo V hV _
  rw [specTo_comp]
  congr 1
  ext x
  exact a.commutes x

theorem isAffine_specObj (B : Type u) [CommRing B] [Algebra (functions V) B]
    (hB : Algebra.WeaklyEtale (functions V) B) : IsAffine (specObj V hV B hB).left :=
  inferInstanceAs (IsAffine (Spec (CommRingCat.of B)))

-- The scheme underlying `specObj` is the spectrum.
noncomputable def specObjIso (B : Type u) [CommRing B] [Algebra (functions V) B]
    (hB : Algebra.WeaklyEtale (functions V) B) :
    (toScheme X).obj (specObj V hV B hB) ≅ Spec (.of B) :=
  Iso.refl _

section Nbhd

variable (Ω : Type u) [Field Ω] [Algebra (functions V) Ω]

-- The étale neighbourhoods of a point, as a diagram of affine objects.
noncomputable def nbhdDiagram : (EtaleNbhd (functions V) Ω)ᵒᵖ ⥤ X.ProEt where
  obj E := specObj V hV E.unop.ring inferInstance
  map f := specMap V hV _ _ f.unop.1
  map_id E := by
    apply (toScheme X).map_injective
    rw [toScheme_specMap, CategoryTheory.Functor.map_id]
    exact Spec.map_id _
  map_comp f g := by
    apply (toScheme X).map_injective
    rw [Functor.map_comp]
    exact Spec.map_comp (CommRingCat.ofHom g.unop.1.toRingHom)
      (CommRingCat.ofHom f.unop.1.toRingHom)

-- The henselian local ring of a field-valued point.
noncomputable def henselRing : Type u := (colimit (EtaleNbhd.diagram (functions V) Ω) :)

noncomputable instance instCommRingHenselRing : CommRing (henselRing V Ω) :=
  inferInstanceAs (CommRing (colimit (EtaleNbhd.diagram (functions V) Ω) :))

-- The colimit cocone of the étale neighbourhoods.
noncomputable abbrev henselCocone : Cocone (EtaleNbhd.diagram (functions V) Ω) :=
  colimit.cocone _

-- The map from an étale neighbourhood to the henselian local ring.
noncomputable def toHensel (E : EtaleNbhd (functions V) Ω) : E.ring →+* henselRing V Ω :=
  EtaleNbhd.toColim (henselCocone V Ω) E

theorem toHensel_algebraMap (E E' : EtaleNbhd (functions V) Ω) (r : functions V) :
    toHensel V Ω E (algebraMap _ _ r) = toHensel V Ω E' (algebraMap _ _ r) := by
  have h : ∀ {E E' : EtaleNbhd (functions V) Ω} (g : E ⟶ E'),
      toHensel V Ω E (algebraMap _ _ r) = toHensel V Ω E' (algebraMap _ _ r) := fun {E E'} g ↦ by
    refine (EtaleNbhd.toColim_map (henselCocone V Ω) g _).symm.trans ?_
    exact congrArg (EtaleNbhd.toColim (henselCocone V Ω) E') (g.1.commutes r)
  exact (h (IsFiltered.leftToMax E E')).trans (h (IsFiltered.rightToMax E E')).symm

noncomputable instance instAlgebraHenselRing : Algebra (functions V) (henselRing V Ω) :=
  ((toHensel V Ω (IsFiltered.nonempty (C := EtaleNbhd (functions V) Ω)).some).comp
    (algebraMap _ _)).toAlgebra

-- `toHensel` as an algebra map.
noncomputable def toHenselₐ (E : EtaleNbhd (functions V) Ω) : E.ring →ₐ[functions V] henselRing
    V Ω :=
  { toRingHom := toHensel V Ω E
    commutes' := fun r ↦ toHensel_algebraMap V Ω E _ r }

theorem weaklyEtale_henselRing : Algebra.WeaklyEtale (functions V) (henselRing V Ω) := by
  exact weaklyEtale_colimit (R := functions V)
    (colimit.isColimit (EtaleNbhd.diagram (functions V) Ω))
    (fun E ↦ algebraMap _ E.ring) (algebraMap _ (henselRing V Ω))
    (fun E ↦ RingHom.ext fun r ↦ toHensel_algebraMap V Ω E _ r)
    (fun _ _ g ↦ flat_of_etale g.1) (fun E ↦ weaklyEtale_toAlgebra (A := E.ring))

-- The henselian local ring of a field-valued point, as an object of the pro-étale site.
noncomputable def henselObj : X.ProEt :=
  specObj V hV (henselRing V Ω) (weaklyEtale_henselRing V Ω)

-- The projection from the henselian local ring to an étale neighbourhood.
noncomputable def henselπ (E : EtaleNbhd (functions V) Ω) :
    henselObj V hV Ω ⟶ specObj V hV E.ring inferInstance :=
  specMap V hV inferInstance (weaklyEtale_henselRing V Ω) (toHenselₐ V Ω E)

-- The structure morphism of the henselian local ring.
noncomputable def henselι : henselObj V hV Ω ⟶ V :=
  specι V hV (henselRing V Ω) (weaklyEtale_henselRing V Ω)

theorem henselπ_ι (E : EtaleNbhd (functions V) Ω) :
    henselπ V hV Ω E ≫ specι V hV E.ring inferInstance = henselι V hV Ω :=
  specMap_ι V hV _ _ _

-- The scheme underlying `henselObj` is the spectrum of the henselian local ring.
noncomputable def henselObjIso :
    (toScheme X).obj (henselObj V hV Ω) ≅ Spec (.of (henselRing V Ω)) :=
  Iso.refl _

theorem henselπ_map {E E' : EtaleNbhd (functions V) Ω} (g : E ⟶ E') :
    henselπ V hV Ω E' ≫ specMap V hV inferInstance inferInstance g.1 = henselπ V hV Ω E := by
  apply (toScheme X).map_injective
  rw [Functor.map_comp]
  refine (Spec.map_comp (CommRingCat.ofHom g.1.toRingHom)
    (CommRingCat.ofHom (toHenselₐ V Ω E').toRingHom)).symm.trans ?_
  refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun x ↦ ?_))
  exact EtaleNbhd.toColim_map (henselCocone V Ω) g x

-- The henselian local ring as a cone over the étale neighbourhoods.
noncomputable def nbhdCone : Cone (nbhdDiagram V hV Ω) where
  pt := henselObj V hV Ω
  π :=
    { app := fun E ↦ henselπ V hV Ω E.unop
      naturality := fun _ _ f ↦
        (Category.id_comp _).trans (henselπ_map V hV Ω f.unop).symm }

theorem nonempty_isLimit_nbhdCone : Nonempty (IsLimit (nbhdCone V hV Ω)) := by
  apply nonempty_isLimit_of_toScheme
  have h1 : IsLimit (henselCocone V Ω).op :=
    (colimit.isColimit (EtaleNbhd.diagram (functions V) Ω)).op
  have h2 : IsLimit (Scheme.Spec.mapCone (henselCocone V Ω).op) := isLimitOfPreserves Scheme.Spec h1
  exact h2

theorem henselianLocalRing_henselRing : HenselianLocalRing (henselRing V Ω) :=
  EtaleNbhd.henselianLocalRing (colimit.isColimit (EtaleNbhd.diagram (functions V) Ω))

end Nbhd

end MathlibExt.AlgebraicGeometry.ProEtaleVanishing

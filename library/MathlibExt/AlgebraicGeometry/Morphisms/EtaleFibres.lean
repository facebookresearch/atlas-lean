/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.Morphisms.FiberAffine
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
public import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
public import Mathlib.RingTheory.Unramified.Locus
import Mathlib.AlgebraicGeometry.Sites.EtalePoint
import Mathlib.RingTheory.Kaehler.TensorProduct
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.RingHom.Unramified

/-!
# Étale morphisms are the flat morphisms with étale fibres

* `AlgebraicGeometry.etale_iff_flat_and_etale_fiberToSpecResidueField`: a morphism of schemes
  locally of finite presentation is étale if and only if it is flat and all its fibres
  `X_y ⟶ Spec κ(y)` are étale.
* `AlgebraicGeometry.formallyUnramified_of_etale_fiberToSpecResidueField`: a morphism locally of
  finite type with étale fibres is formally unramified.
* `Algebra.formallyUnramified_of_formallyUnramified_fiber`: an algebra essentially of finite type
  whose fibres `κ(𝔭) ⊗[R] S` are formally unramified is formally unramified.

The forward implication is Mathlib's: étale morphisms are flat and stable under base change. For
the converse, unramifiedness is checked on affine opens, where the fibre of `Spec S ⟶ Spec R` at
`𝔭` is `Spec (κ(𝔭) ⊗[R] S)`. There, `Ω[S⁄R]` is a finite `S`-module whose base change to each
residue field of `S` factors through the differentials of a fibre, so it vanishes; and a flat,
formally unramified morphism locally of finite presentation is étale.

Reference: the Stacks project, Morphisms of Schemes, Lemma 29.37.8 (Tag 02GM).
-/

@[expose] public section

open TensorProduct

universe u

-- Unramifiedness through the fibres. Let `R → S` be essentially of finite type. If every
-- fibre `κ(𝔭) ⊗[R] S` is formally unramified over `κ(𝔭)`, then `S` is formally unramified over `R`:
-- the module of differentials `Ω[S⁄R]` is finite, and its base change to every residue field of `S`
-- factors through the differentials of a fibre, which vanish.
theorem Algebra.formallyUnramified_of_formallyUnramified_fiber {R S : Type*} [CommRing R]
    [CommRing S] [Algebra R S] [Algebra.EssFiniteType R S]
    (H : ∀ (p : Ideal R) [p.IsPrime], Algebra.FormallyUnramified p.ResidueField (p.Fiber S)) :
    Algebra.FormallyUnramified R S := by
  rw [← Algebra.unramifiedLocus_eq_univ_iff, Algebra.unramifiedLocus_eq_compl_support]
  refine Set.eq_univ_of_forall fun q => ?_
  rw [Set.mem_compl_iff, Module.mem_support_iff_nontrivial_residueField_tensorProduct,
    not_nontrivial_iff_subsingleton]
  set p := q.asIdeal.comap (algebraMap R S)
  have : Algebra.FormallyUnramified p.ResidueField (p.Fiber S) := H p
  let _ : Algebra S (p.Fiber S) := Algebra.TensorProduct.rightAlgebra
  have : Algebra.IsPushout R p.ResidueField S (p.Fiber S) := inferInstance
  have h1 : Subsingleton (p.Fiber S ⊗[S] Ω[S⁄R]) :=
    (KaehlerDifferential.tensorKaehlerEquiv R p.ResidueField S (p.Fiber S)).subsingleton_congr.mpr
      inferInstance
  let ψ : p.ResidueField →ₐ[R] q.asIdeal.ResidueField :=
    { Ideal.ResidueField.map p q.asIdeal (algebraMap R S) rfl with
      commutes' := fun r => by
        simp [Ideal.ResidueField.map, IsScalarTower.algebraMap_apply R S q.asIdeal.ResidueField] }
  let φ : p.Fiber S →ₐ[R] q.asIdeal.ResidueField :=
    Algebra.TensorProduct.lift ψ (IsScalarTower.toAlgHom R S q.asIdeal.ResidueField)
      fun _ _ => Commute.all _ _
  let _ : Algebra (p.Fiber S) q.asIdeal.ResidueField := φ.toRingHom.toAlgebra
  have : IsScalarTower S (p.Fiber S) q.asIdeal.ResidueField :=
    IsScalarTower.of_algebraMap_eq fun s => by
      change algebraMap S q.asIdeal.ResidueField s = φ (1 ⊗ₜ s)
      simp [φ]
  exact (TensorProduct.AlgebraTensorModule.cancelBaseChange S (p.Fiber S)
    q.asIdeal.ResidueField q.asIdeal.ResidueField Ω[S⁄R]).symm.subsingleton

namespace AlgebraicGeometry

open CategoryTheory Limits

-- The affine case: a ring map essentially of finite type whose scheme-theoretic fibres are étale
-- is formally unramified.
private theorem formallyUnramified_specMap_of_etale_fiber (R S : Type u) [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.EssFiniteType R S]
    (H : ∀ p, Etale ((Spec.map (CommRingCat.ofHom (algebraMap R S))).fiberToSpecResidueField p)) :
    FormallyUnramified (Spec.map (CommRingCat.ofHom (algebraMap R S))) := by
  rw [HasRingHomProperty.Spec_iff (P := @FormallyUnramified), CommRingCat.hom_ofHom,
    RingHom.formallyUnramified_algebraMap]
  refine Algebra.formallyUnramified_of_formallyUnramified_fiber fun p _ => ?_
  have := H ⟨p, ‹_›⟩
  have h : Etale (Spec.map (CommRingCat.ofHom (algebraMap p.ResidueField (p.Fiber S)))) := by
    have key := Arrow.inv_left_hom_right (Spec.fiberToSpecResidueFieldIso R S ⟨p, ‹_›⟩).hom
    simp only [Arrow.mk_hom] at key
    rw [← key]
    infer_instance
  rw [HasRingHomProperty.Spec_iff (P := @Etale), CommRingCat.hom_ofHom,
    RingHom.etale_algebraMap] at h
  infer_instance

-- Étale fibres along a pullback by an open immersion.
private theorem etale_fiberToSpecResidueField_of_isPullback {P X Y Z : Scheme.{u}} {fst : P ⟶ X}
    {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z} (h : IsPullback fst snd f g) [IsOpenImmersion g]
    (y : Y) [hE : Etale (f.fiberToSpecResidueField (g y))] :
    Etale (snd.fiberToSpecResidueField y) := by
  have := isIso_fiberMap_of_isPullback h y
  have hcomm : pullback.map snd (Y.fromSpecResidueField y) f (Z.fromSpecResidueField (g y)) fst
      (Spec.map (g.residueFieldMap y)) g h.w.symm (by simp) ≫ f.fiberToSpecResidueField (g y) =
      snd.fiberToSpecResidueField y ≫ Spec.map (g.residueFieldMap y) :=
    pullback.lift_snd _ _ _
  have h1 : Etale (snd.fiberToSpecResidueField y ≫ Spec.map (g.residueFieldMap y)) := by
    rw [← hcomm]
    set Φ := pullback.map snd (Y.fromSpecResidueField y) f (Z.fromSpecResidueField (g y)) fst
      (Spec.map (g.residueFieldMap y)) g h.w.symm (by simp)
    have : Etale Φ := Etale.instOfIsOpenImmersion Φ
    exact @Etale.etale_comp _ _ Φ _ _ this hE
  rw [show snd.fiberToSpecResidueField y = (snd.fiberToSpecResidueField y ≫
      Spec.map (g.residueFieldMap y)) ≫ inv (Spec.map (g.residueFieldMap y)) by simp]
  infer_instance

-- Étale fibres after restriction to an open of the source.
private theorem etale_fiberToSpecResidueField_comp {U X Y : Scheme.{u}} (i : U ⟶ X)
    [IsOpenImmersion i] (f : X ⟶ Y) (y : Y) [hE : Etale (f.fiberToSpecResidueField y)] :
    Etale ((i ≫ f).fiberToSpecResidueField y) := by
  rw [← fiberMap_comp_fiberToSpecResidueField]
  set Φ := pullback.map (i ≫ f) (Y.fromSpecResidueField y) f (Y.fromSpecResidueField y) i (𝟙 _)
    (𝟙 _) (by simp) (by simp)
  have : Etale Φ := Etale.instOfIsOpenImmersion Φ
  exact @Etale.etale_comp _ _ Φ _ _ this hE

-- The affine case, for a morphism of affine schemes.
private theorem formallyUnramified_of_etale_fiber_spec {R S : CommRingCat.{u}} (h : Spec S ⟶ Spec R)
    [LocallyOfFiniteType h] (hfib : ∀ y, Etale (h.fiberToSpecResidueField y)) :
    FormallyUnramified h := by
  have hft : LocallyOfFiniteType h := inferInstance
  rw [← Spec.map_preimage h] at hfib hft ⊢
  set φ := Spec.preimage h
  algebraize [φ.hom]
  have : Algebra.FiniteType R S := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)] at hft
    exact RingHom.finiteType_algebraMap.mp hft
  exact formallyUnramified_specMap_of_etale_fiber R S hfib

-- A morphism of schemes locally of finite type whose fibres `X_y ⟶ Spec κ(y)` are all étale is
-- formally unramified.
theorem formallyUnramified_of_etale_fiberToSpecResidueField {X Y : Scheme.{u}} (f : X ⟶ Y)
    [LocallyOfFiniteType f] (H : ∀ y, Etale (f.fiberToSpecResidueField y)) :
    FormallyUnramified f := by
  have := HasRingHomProperty.instIsZariskiLocalAtTarget @FormallyUnramified
  rw [IsZariskiLocalAtTarget.iff_of_openCover (P := @FormallyUnramified) Y.affineCover]
  intro i
  have := HasRingHomProperty.instIsZariskiLocalAtSource (P := @FormallyUnramified)
  change FormallyUnramified (pullback.snd f (Y.affineCover.f i))
  refine IsZariskiLocalAtSource.of_openCover (P := @FormallyUnramified)
    (pullback f (Y.affineCover.f i)).affineCover fun j => ?_
  set h := (pullback f (Y.affineCover.f i)).affineCover.f j ≫ pullback.snd f (Y.affineCover.f i)
  have hfib : ∀ y, Etale (h.fiberToSpecResidueField y) := by
    intro y
    have := H (Y.affineCover.f i y)
    have : Etale ((pullback.snd f (Y.affineCover.f i)).fiberToSpecResidueField y) :=
      etale_fiberToSpecResidueField_of_isPullback (IsPullback.of_hasPullback _ _) y
    exact etale_fiberToSpecResidueField_comp _ (pullback.snd f (Y.affineCover.f i)) y
  have hft : LocallyOfFiniteType h := by
    dsimp only [h]
    infer_instance
  exact @formallyUnramified_of_etale_fiber_spec _ _ h hft hfib

/-- **Étale morphisms are the flat morphisms with étale fibres.** A morphism of schemes `f : X ⟶ Y`
locally of finite presentation is étale if and only if it is flat and every fibre
`X_y ⟶ Spec κ(y)` is étale. The Stacks project, Morphisms of Schemes, Lemma 29.37.8 (Tag 02GM),
for the reverse implication. -/
@[stacks 02GM "and its converse"]
theorem etale_iff_flat_and_etale_fiberToSpecResidueField {X Y : Scheme.{u}} (f : X ⟶ Y)
    [LocallyOfFinitePresentation f] :
    Etale f ↔ Flat f ∧ ∀ y, Etale (f.fiberToSpecResidueField y) := by
  refine ⟨fun _ => ⟨inferInstance, fun y => inferInstance⟩, fun ⟨hflat, H⟩ => ?_⟩
  exact Etale.iff_flat_and_formallyUnramified.mpr
    ⟨hflat, formallyUnramified_of_etale_fiberToSpecResidueField f H, inferInstance⟩

end AlgebraicGeometry

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.OrdinaryRightDerivedAmplitude.UpperAmplitudeRetraction
public import MathlibExt.Algebra.Homology.OrdinaryRightDerivedAmplitude.DimensionDecomposition
public import MathlibExt.Algebra.Homology.OrdinaryRightDerivedAmplitude.CoefficientChartSquares
public import MathlibExt.Algebra.Homology.OrdinaryRightDerivedAmplitude.CoefficientTransport
public import MathlibExt.Algebra.Category.ModuleCat.IntegerQuotientDerivedCoefficientClient
public import Mathlib.Algebra.Category.ModuleCat.EpiMono
public import Mathlib.Tactic

/-!
# An original split restriction functor with a nonidentity shear

The restriction from modules over ZMod 4 to integer modules admits an original
split inclusion into two copies, with coordinates x ↦ (x, 2x). The first projection
retracts it, and the complementary projection is (u, v) ↦ v - 2u. These maps give an
original identity decomposition and an actual zero-dimensional larger functor.

The inclusion is not an isomorphism at the free ZMod 4 module. A nonidentity shear
relates it to the standard inclusion, and the original shear square is read by the
coefficient-chart API. All derived identities and bounds use the original maps.
-/

@[expose] public noncomputable section

open CategoryTheory Limits HomologicalComplex
open CategoryTheory.IntegerQuotientDerivedCoefficientClient

namespace MathlibExtTest.OriginalSplitFunctorDimension

private abbrev C := ModuleCat.{0} (ZMod 4)
private abbrev D := ModuleCat.{0} ℤ
private abbrev F : C ⥤ D := integerQuotientRestriction
private abbrev θ : F ⟶ F := integerQuotientDouble

private lemma naturalTransform_ext
    {A B : Type*} [Category* A] [Category* B] {P Q : A ⥤ B}
    {s t : P ⟶ Q} (h : ∀ M, s.app M = t.app M) : s = t := by
  ext M
  exact h M

private def twoCopyFunctor : D ⥤ D where
  obj M := ModuleCat.of ℤ (M × M)
  map f := ModuleCat.ofHom (LinearMap.prodMap f.hom f.hom)
  map_id M := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    rfl
  map_comp f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    rfl

private instance : twoCopyFunctor.Additive where
  map_add f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    rfl

private abbrev G : C ⥤ D := F ⋙ twoCopyFunctor

private def standardInclusion : F ⟶ G where
  app M := ModuleCat.ofHom
    ((LinearMap.id : F.obj M →ₗ[ℤ] F.obj M).prod (0 : F.obj M →ₗ[ℤ] F.obj M))
  naturality {M N} f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change ((F.map f).hom x, (0 : F.obj N)) =
      ((F.map f).hom x, (F.map f).hom (0 : F.obj M))
    rw [map_zero]

private def splitInclusion : F ⟶ G where
  app M := ModuleCat.ofHom
    ((LinearMap.id : F.obj M →ₗ[ℤ] F.obj M).prod (θ.app M).hom)
  naturality {M N} f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    have hθ := congrArg (fun k : F.obj M ⟶ F.obj N => k.hom x) (θ.naturality f)
    change ((F.map f).hom x, (θ.app N).hom ((F.map f).hom x)) =
      ((F.map f).hom x, (F.map f).hom ((θ.app M).hom x))
    exact Prod.ext rfl hθ

private def splitProjection : G ⟶ F where
  app M := ModuleCat.ofHom (LinearMap.fst ℤ (F.obj M) (F.obj M))
  naturality f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    rfl

private def complementInclusion : F ⟶ G where
  app M := ModuleCat.ofHom
    ((0 : F.obj M →ₗ[ℤ] F.obj M).prod (LinearMap.id : F.obj M →ₗ[ℤ] F.obj M))
  naturality {M N} f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change ((0 : F.obj N), (F.map f).hom x) =
      ((F.map f).hom (0 : F.obj M), (F.map f).hom x)
    rw [map_zero]

private def complementProjection : G ⟶ F where
  app M := ModuleCat.ofHom
    (LinearMap.snd ℤ (F.obj M) (F.obj M) -
      (θ.app M).hom.comp (LinearMap.fst ℤ (F.obj M) (F.obj M)))
  naturality {M N} f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    have hθ := congrArg (fun k : F.obj M ⟶ F.obj N => k.hom z.1) (θ.naturality f)
    change (F.map f).hom z.2 - (θ.app N).hom ((F.map f).hom z.1) =
      (F.map f).hom (z.2 - (θ.app M).hom z.1)
    rw [map_sub]
    exact congrArg (fun y : F.obj N => (F.map f).hom z.2 - y) hθ

private lemma split_retraction : splitInclusion ≫ splitProjection = 𝟙 F := by
  apply naturalTransform_ext
  intro M
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

private lemma complement_retraction : complementInclusion ≫ complementProjection = 𝟙 F := by
  apply naturalTransform_ext
  intro M
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change x - (θ.app M).hom (0 : F.obj M) = x
  rw [map_zero, sub_zero]

private lemma original_cross_zero : complementInclusion ≫ splitProjection = 0 := by
  apply naturalTransform_ext
  intro M
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

private lemma original_sum_identity :
    splitProjection ≫ splitInclusion + complementProjection ≫ complementInclusion = 𝟙 G := by
  apply naturalTransform_ext
  intro M
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change (z.1 + (0 : F.obj M),
      (θ.app M).hom z.1 + (z.2 - (θ.app M).hom z.1)) = z
  exact Prod.ext (add_zero z.1) ((add_comm _ _).trans (sub_add_cancel _ _))

private def shearHom : G ⟶ G where
  app M := ModuleCat.ofHom
    ((LinearMap.fst ℤ (F.obj M) (F.obj M)).prod
      (LinearMap.snd ℤ (F.obj M) (F.obj M) +
        (θ.app M).hom.comp (LinearMap.fst ℤ (F.obj M) (F.obj M))))
  naturality {M N} f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    have hθ := congrArg (fun k : F.obj M ⟶ F.obj N => k.hom z.1) (θ.naturality f)
    change ((F.map f).hom z.1,
        (F.map f).hom z.2 + (θ.app N).hom ((F.map f).hom z.1)) =
      ((F.map f).hom z.1, (F.map f).hom (z.2 + (θ.app M).hom z.1))
    rw [map_add]
    exact Prod.ext rfl (congrArg (fun y : F.obj N => (F.map f).hom z.2 + y) hθ)

private def shearInv : G ⟶ G where
  app M := ModuleCat.ofHom
    ((LinearMap.fst ℤ (F.obj M) (F.obj M)).prod
      (LinearMap.snd ℤ (F.obj M) (F.obj M) -
        (θ.app M).hom.comp (LinearMap.fst ℤ (F.obj M) (F.obj M))))
  naturality {M N} f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    have hθ := congrArg (fun k : F.obj M ⟶ F.obj N => k.hom z.1) (θ.naturality f)
    change ((F.map f).hom z.1,
        (F.map f).hom z.2 - (θ.app N).hom ((F.map f).hom z.1)) =
      ((F.map f).hom z.1, (F.map f).hom (z.2 - (θ.app M).hom z.1))
    rw [map_sub]
    exact Prod.ext rfl (congrArg (fun y : F.obj N => (F.map f).hom z.2 - y) hθ)

private def originalShearIso : G ≅ G where
  hom := shearHom
  inv := shearInv
  hom_inv_id := by
    apply naturalTransform_ext
    intro M
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    change (z.1, (z.2 + (θ.app M).hom z.1) - (θ.app M).hom z.1) = z
    exact Prod.ext rfl (add_sub_cancel_right _ _)
  inv_hom_id := by
    apply naturalTransform_ext
    intro M
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    change (z.1, (z.2 - (θ.app M).hom z.1) + (θ.app M).hom z.1) = z
    exact Prod.ext rfl (sub_add_cancel _ _)

private lemma standard_comp_shear : standardInclusion ≫ originalShearIso.hom = splitInclusion := by
  apply naturalTransform_ext
  intro M
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (x, (0 : F.obj M) + (θ.app M).hom x) = (x, (θ.app M).hom x)
  rw [zero_add]

private abbrev freeFour : C := ModuleCat.of (ZMod 4) (ZMod 4)

private lemma original_shear_ne_identity : originalShearIso.hom ≠ 𝟙 G := by
  intro h
  have hm := congrArg (fun τ : G ⟶ G =>
    (τ.app freeFour).hom ((1 : ZMod 4), (0 : ZMod 4))) h
  have hs := congrArg Prod.snd hm
  change (0 : ZMod 4) + (θ.app freeFour).hom (1 : ZMod 4) = 0 at hs
  rw [zero_add] at hs
  have hθ : (θ.app freeFour).hom (1 : ZMod 4) = (1 : ZMod 4) + 1 :=
    integerQuotientDouble_app_apply freeFour 1
  rw [hθ] at hs
  exact (by decide : (1 : ZMod 4) + 1 ≠ 0) hs

private lemma splitInclusion_not_isIso_at_free : ¬IsIso (splitInclusion.app freeFour) := by
  intro h
  letI := h
  have hret : splitInclusion.app freeFour ≫ splitProjection.app freeFour =
      𝟙 (F.obj freeFour) :=
    congrArg (fun τ : F ⟶ F => τ.app freeFour) split_retraction
  have hrev : splitProjection.app freeFour ≫ splitInclusion.app freeFour =
      𝟙 (G.obj freeFour) := by
    apply (cancel_epi (splitInclusion.app freeFour)).mp
    rw [← Category.assoc, hret, Category.id_comp, Category.comp_id]
  have hv := congrArg (fun k : G.obj freeFour ⟶ G.obj freeFour =>
    k.hom ((0 : ZMod 4), (1 : ZMod 4))) hrev
  have hs := congrArg Prod.snd hv
  change (θ.app freeFour).hom (0 : ZMod 4) = (1 : ZMod 4) at hs
  rw [map_zero] at hs
  exact zero_ne_one hs

private lemma splitInclusion_not_isIso : ¬IsIso splitInclusion := by
  intro h
  letI := h
  exact splitInclusion_not_isIso_at_free (by infer_instance)

private lemma original_dimension_zero : F.HasOrdinaryRightDerivedDimensionLE 0 :=
  Functor.hasOrdinaryRightDerivedDimensionLE_zero_of_exact F

private lemma larger_dimension_zero : G.HasOrdinaryRightDerivedDimensionLE 0 :=
  Functor.hasOrdinaryRightDerivedDimensionLE_of_originalSumIdentity
    splitInclusion splitProjection complementInclusion complementProjection
    original_sum_identity original_dimension_zero original_dimension_zero

private lemma transported_dimension_zero : F.HasOrdinaryRightDerivedDimensionLE 0 :=
  Functor.hasOrdinaryRightDerivedDimensionLE_of_originalRetraction
    splitInclusion splitProjection split_retraction larger_dimension_zero

private lemma larger_upper_amplitude_zero : G.HasInjectiveUpperAmplitudeLE 0 :=
  (Functor.hasOrdinaryRightDerivedDimensionLE_iff_injectiveUpperAmplitude G 0).mp
    larger_dimension_zero

private lemma transported_upper_amplitude_zero : F.HasInjectiveUpperAmplitudeLE 0 :=
  Functor.hasInjectiveUpperAmplitudeLE_of_originalRetraction
    splitInclusion splitProjection split_retraction larger_upper_amplitude_zero

private lemma derived_cross_zero (n : ℕ) :
    NatTrans.rightDerived complementInclusion n ≫ NatTrans.rightDerived splitProjection n = 0 := by
  calc
    NatTrans.rightDerived complementInclusion n ≫ NatTrans.rightDerived splitProjection n =
        NatTrans.rightDerived (complementInclusion ≫ splitProjection) n :=
      (NatTrans.rightDerived_comp complementInclusion splitProjection n).symm
    _ = NatTrans.rightDerived (0 : F ⟶ F) n :=
      congrArg (fun τ : F ⟶ F => NatTrans.rightDerived τ n) original_cross_zero
    _ = 0 := NatTrans.rightDerived_zero F F n

example : splitInclusion ≫ splitProjection = 𝟙 F ∧
    complementInclusion ≫ complementProjection = 𝟙 F ∧
    ¬IsIso splitInclusion ∧ originalShearIso.hom ≠ 𝟙 G ∧
    G.HasOrdinaryRightDerivedDimensionLE 0 ∧ F.HasOrdinaryRightDerivedDimensionLE 0 ∧
    F.HasInjectiveUpperAmplitudeLE 0 ∧ ¬Module.Flat ℤ (ZMod 4) :=
  ⟨split_retraction, complement_retraction, splitInclusion_not_isIso,
    original_shear_ne_identity, larger_dimension_zero, transported_dimension_zero,
    transported_upper_amplitude_zero, integerQuotient_not_flat⟩

example (n : ℕ) :
    NatTrans.rightDerived splitInclusion n ≫ NatTrans.rightDerived splitProjection n =
      𝟙 (F.rightDerived n) ∧
    NatTrans.rightDerived complementInclusion n ≫ NatTrans.rightDerived splitProjection n = 0 :=
  ⟨NatTrans.rightDerived_comp_eq_id_of_comp_eq_id
      splitInclusion splitProjection split_retraction n, derived_cross_zero n⟩

example {M : C} (I J : InjectiveResolution M) (n : ℕ) :
    (Functor.rightDerivedCoefficientIso (Iso.refl F) I n).hom ≫
        (NatTrans.rightDerived splitInclusion n).app M =
      (NatTrans.rightDerived standardInclusion n).app M ≫
        (Functor.rightDerivedCoefficientIso originalShearIso J n).hom := by
  exact Functor.rightDerivedCoefficientIso_original_square_hom
    (Iso.refl F) originalShearIso standardInclusion splitInclusion
    ((Category.id_comp splitInclusion).trans standard_comp_shear.symm) I J n

end MathlibExtTest.OriginalSplitFunctorDimension

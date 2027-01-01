/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.DeligneIllusie.ReductionFlat
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Pullbacks
import MathlibExt.AlgebraicGeometry.IdealSheafComapMul

/-!
# Affine opens on the lifted scheme

Base change along the Witt reduction gives a surjective closed immersion.
Its inverse on opens lets us use the actual rings of sections of the special
fibre, with their usual restriction maps. Only the local lifts of Frobenius
are chosen independently.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.DeligneIllusie

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite PrimeFieldDeRham

variable {p : ℕ} [Fact p.Prime] {X : PrimeFieldScheme p}

abbrev sections (X : PrimeFieldScheme p) (U : X.left.Opens) := Γ(X.left, U)

abbrev res (X : PrimeFieldScheme p) {U V : X.left.Opens} (i : V ≤ U) :
    sections X U →+* sections X V := (X.left.presheaf.map (homOfLE i).op).hom

structure LiftedBasis (p : ℕ) [Fact p.Prime] (X : PrimeFieldScheme p) where
  opens : Set X.left.Opens
  basis : TopologicalSpace.Opens.IsBasis opens
  affine : ∀ U ∈ opens, IsAffineOpen U
  basic : ∀ U ∈ opens, ∀ f : sections X U, X.left.basicOpen f ∈ opens
  B : X.left.Opens → CommRingCat.{0}
  restriction : ∀ {U V : X.left.Opens}, V ≤ U → (B U →+* B V)
  comp : ∀ {U V T : X.left.Opens} (i : V ≤ U) (j : T ≤ V) (x : B U),
    restriction j (restriction i x) = restriction (j.trans i) x
  q : ∀ U, B U →+* sections X U
  natural : ∀ {U V : X.left.Opens} (i : V ≤ U) (x : B U),
    q V (restriction i x) = res X i (q U x)
  lift : ∀ U ∈ opens, Lift p (q U)

namespace LiftedBasis

private theorem spec_surjective (p : ℕ) [Fact p.Prime] :
    Surjective (Spec.map (CommRingCat.ofHom (wittReduction p))) := by
  constructor
  change Function.Surjective (PrimeSpectrum.comap (wittReduction p))
  rw [← Set.range_eq_univ,
    range_comap_of_surjective _ _ (ZMod.ringHom_surjective (wittReduction p)),
    PrimeSpectrum.zeroLocus_eq_univ_iff, ker_reduction]
  exact (Ideal.span_singleton_le_iff_mem _).mpr (show IsNilpotent (p : W p) from ⟨2, p_sq p⟩)

variable {Y : Over (Spec (CommRingCat.of.{0} (W p)))} (j : X.left ⟶ Y.left)
    (hf : IsPullback j X.hom Y.hom (Spec.map (CommRingCat.ofHom (wittReduction p))))

set_option backward.isDefEq.respectTransparency false in
include hf in
private theorem kernel (U : Y.left.Opens) (hu : IsAffineOpen U) :
    RingHom.ker (j.app U).hom = Ideal.span {(p : Γ(Y.left, U))} := by
  have : IsAffine U := hu
  let i := Scheme.ΓSpecIso (CommRingCat.of (W p))
  let k := Scheme.ΓSpecIso (CommRingCat.of (ZMod p))
  let V := j ⁻¹ᵁ U
  have sq := isPushout_appTop_of_isPullback ((isPullback_morphismRestrict j U).paste_vert hf)
  have h : IsPushout (i.inv ≫ (U.ι ≫ Y.hom).appTop ≫ U.topIso.hom)
      (CommRingCat.ofHom (wittReduction p)) (j.app U)
      (k.inv ≫ (V.ι ≫ X.hom).appTop ≫ V.topIso.hom) := by
    refine sq.of_iso i U.topIso k V.topIso (by simp) ?_ ?_ (by simp)
    · rw [← Iso.inv_comp_eq, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality]
      simp [k]
    · rw [← Scheme.Hom.resLE_eq_morphismRestrict, Scheme.Hom.appTop,
        Scheme.Hom.resLE_app_top, Scheme.Hom.app_eq_appLE]
      simp [V]
  rw [IdealSheafComapMulAux.ker_eq_map_ker_of_isPushout h
      (ZMod.ringHom_surjective (wittReduction p)),
    CommRingCat.hom_ofHom, ker_reduction, Ideal.map_span, Set.image_singleton, map_natCast]

include hf in
theorem exists_basis [Smooth Y.hom] : Nonempty (LiftedBasis p X) := by
  have : IsClosedImmersion j := MorphismProperty.of_isPullback
    (P := @IsClosedImmersion) hf.flip
      (IsClosedImmersion.spec_of_surjective _ (ZMod.ringHom_surjective (wittReduction p)))
  have : Surjective j :=
    MorphismProperty.of_isPullback (P := @Surjective) hf.flip (spec_surjective p)
  have exists_up (U : X.left.Opens) : ∃ V : Y.left.Opens, j ⁻¹ᵁ V = U := by
    obtain ⟨V, hV, e⟩ := j.isClosedEmbedding.isInducing.isOpen_iff.mp U.isOpen
    exact ⟨⟨V, hV⟩, TopologicalSpace.Opens.ext e⟩
  choose up eq using exists_up
  have mono : Monotone up := by
    intro U V h y
    obtain ⟨x, rfl⟩ := j.surjective y
    change x ∈ j ⁻¹ᵁ up U → x ∈ j ⁻¹ᵁ up V
    rw [eq, eq]
    exact fun hx => h hx
  have inv (V : Y.left.Opens) : up (j ⁻¹ᵁ V) = V := by
    ext y
    obtain ⟨x, rfl⟩ := j.surjective y
    change x ∈ j ⁻¹ᵁ up (j ⁻¹ᵁ V) ↔ x ∈ j ⁻¹ᵁ V
    rw [eq]
  refine ⟨{ opens := {U | IsAffineOpen (up U)}
            basis := ?_
            affine := ?_
            basic := ?_
            B := fun U => Γ(Y.left, up U)
            restriction := fun i => (Y.left.presheaf.map (homOfLE (mono i)).op).hom
            comp := ?_
            q := fun U => (j.appLE (up U) U (eq U).ge).hom
            natural := ?_
            lift := ?_ }⟩
  · rw [TopologicalSpace.Opens.isBasis_iff_nbhd]
    intro U x hx
    have hx' : j x ∈ up U := (show x ∈ j ⁻¹ᵁ up U by rwa [eq])
    obtain ⟨V, hV, h, le⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp
      Y.left.isBasis_affineOpens hx'
    exact ⟨j ⁻¹ᵁ V, show IsAffineOpen (up (j ⁻¹ᵁ V)) by rwa [inv], h,
      (j.preimage_mono le).trans (eq U).le⟩
  · intro U hu
    exact (eq U) ▸ (show IsAffineOpen (up U) from hu).preimage j
  · intro U hu
    suffices ∀ (V : Y.left.Opens), j ⁻¹ᵁ V = U → IsAffineOpen V →
        ∀ f : sections X U, IsAffineOpen (up (X.left.basicOpen f)) from this (up U) (eq U) hu
    intro V e hV f
    subst U
    obtain ⟨g, rfl⟩ := j.app_surjective V hV f
    rw [← Scheme.preimage_basicOpen, inv]
    exact hV.basicOpen g
  · intro U V T i k x
    change (Y.left.presheaf.map _ ≫ Y.left.presheaf.map _) x = _
    rw [← Functor.map_comp]
    rfl
  · intro U V i x
    change (Y.left.presheaf.map _ ≫ j.appLE _ _ _) x = (j.appLE _ _ _ ≫ X.left.presheaf.map _) x
    rw [Scheme.Hom.map_appLE, Scheme.Hom.appLE_map]
  · intro U hu
    suffices ∀ (V : Y.left.Opens) (h : j ⁻¹ᵁ V = U), IsAffineOpen V →
        Nonempty (Lift p (j.appLE V U h.ge).hom) from (this (up U) (eq U) hu).some
    intro V h hV
    subst U
    rw [← Scheme.Hom.app_eq_appLE]
    let w := (Scheme.ΓSpecIso (CommRingCat.of (W p))).inv ≫ Y.hom.appLE ⊤ V le_top
    exact Lift.exists_lift p w.hom (RingHom.Smooth.comp
      (RingHom.Smooth.of_bijective (ConcreteCategory.bijective_of_isIso
        (Scheme.ΓSpecIso (CommRingCat.of (W p))).inv))
      (Y.hom.smooth_appLE (isAffineOpen_top _) hV le_top))
      _ (j.app_surjective V hV) (kernel j hf V hV)

end LiftedBasis

end MathlibExt.AlgebraicGeometry.DeligneIllusie

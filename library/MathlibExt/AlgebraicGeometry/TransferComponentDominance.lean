/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.TransferProjectionSquare
import MathlibExt.RingTheory.TransferComponentHeight
import MathlibExt.AlgebraicGeometry.SmoothComponents
import MathlibExt.Algebra.Smooth.Localization
import MathlibExt.AlgebraicGeometry.SmoothReduced
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.RingTheory.LocalProperties.IntegrallyClosed

/-!
# Dominance of intersection components

A finite map from an integral scheme onto an open component of a smooth scheme
lifts generalizations after locally finite type base change. In particular, every
component of the intersection dominates the first support.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace MathlibExt.AlgebraicGeometry.FiniteTransferCycleModels

section

variable {k : Type} [Field k] {G H X Z : Scheme.{0}} (s : X ⟶ Spec (.of k)) [Smooth s]
    {p : Z ⟶ G} {r : Z ⟶ H} {f : G ⟶ X} {g : H ⟶ X}

include s in
private theorem generalizingMap_affine (h : IsPullback p r f g)
    [IsAffine H] [IsAffine X] [IsAffine G] [IsFinite g] [Surjective g]
    [IsIntegral H] [LocallyOfFiniteType f] : GeneralizingMap p := by
  have : IsAffine Z := .of_isPullback h
  have : IsReduced X := isReduced_of_smooth_over_field (g := s) inferInstance
  have := IsSchemeTheoreticallyDominant.of_isDominant g
  have hg : Function.Injective g.appTop.hom := g.app_injective ⊤
  have : IsDomain Γ(X, ⊤) := hg.isDomain
  let e := (Scheme.ΓSpecIso (.of k)).symm.commRingCatIsoToRingEquiv
  let := (s.appTop.hom.comp e.toRingHom).toAlgebra
  have hs : s.appTop.hom.Smooth := (HasRingHomProperty.iff_of_isAffine (P := @Smooth)).mp
    inferInstance
  have : Algebra.Smooth k Γ(X, ⊤) := (RingHom.Smooth.of_bijective e.bijective).comp hs
  have : IsIntegrallyClosed Γ(X, ⊤) := IsIntegrallyClosed.of_localization_maximal fun q _ _ ↦
    (Algebra.Smooth.isDomain_and_isIntegrallyClosed_of_isLocalization_atPrime
      k Γ(X, ⊤) q (Localization.AtPrime q)).2
  have hf : f.appTop.hom.FiniteType :=
    (HasRingHomProperty.iff_of_isAffine (P := @LocallyOfFiniteType)).mp inferInstance
  apply (MorphismProperty.arrow_mk_iso_iff (topologically GeneralizingMap)
    (arrowIsoSpecΓOfIsAffine p)).mpr
  exact CommRingCat.generalizingMap_pushout_of_integral
    (isPushout_appTop_of_isPullback h.flip) hg g.finite_appTop.to_isIntegral hf

include s in
/-- In `Scheme.{0}`, a finite map from an integral scheme to a scheme smooth over a
field lifts generalizations after any locally finite type base change if its range is open. -/
public theorem generalizingMap_of_finite_open_range (h : IsPullback p r f g)
    [IsFinite g] [IsIntegral H] [LocallyOfFiniteType f] (hg : IsOpen (Set.range g)) :
    GeneralizingMap p := by
  intro z y hy
  have he : f (p z) = g (r z) := congrArg (fun m : Z ⟶ X ↦ m z) h.w
  obtain ⟨V, hV, hzV, hVg⟩ := exists_isAffineOpen_mem_and_subset
    (show f (p z) ∈ (⟨Set.range g, hg⟩ : X.Opens) from ⟨r z, he.symm⟩)
  obtain ⟨W, hW, hzW, hWf⟩ := exists_isAffineOpen_mem_and_subset
    (show p z ∈ f ⁻¹ᵁ V from hzV)
  change W ≤ f ⁻¹ᵁ V at hWf
  let O := p ⁻¹ᵁ W ⊓ r ⁻¹ᵁ (g ⁻¹ᵁ V)
  have hz : z ∈ O := ⟨hzW, show g (r z) ∈ V from he ▸ hzV⟩
  have h' := Scheme.Hom.isPullback_resLE h (show g ⁻¹ᵁ V ≤ g ⁻¹ᵁ V from le_rfl)
    (show W ≤ f ⁻¹ᵁ V from hWf) (show O = _ from rfl)
  rw [Scheme.Hom.resLE_eq_morphismRestrict] at h'
  have : IsAffine V := hV
  have : IsAffine W := hW
  have : IsAffine (g ⁻¹ᵁ V) := hV.preimage g
  have : Nonempty (g ⁻¹ᵁ V) := ⟨⟨r z, hz.2⟩⟩
  have := isIntegral_of_isOpenImmersion (g ⁻¹ᵁ V).ι
  have : Surjective (g ∣_ V) := by
    constructor
    intro x
    obtain ⟨u, hu⟩ := hVg x.2
    exact ⟨⟨u, show g u ∈ V from hu.symm ▸ x.2⟩,
      Subtype.ext ((morphismRestrict_base_coe g V _).trans hu)⟩
  have ht : LocallyOfFiniteType (f.resLE V W hWf ≫ V.ι) := by
    rw [Scheme.Hom.resLE_comp_ι]
    infer_instance
  have := locallyOfFiniteType_of_comp (f.resLE V W hWf) V.ι
  have hl := generalizingMap_affine (V.ι ≫ s) h'
  have hcomp := hl.comp W.ι.isOpenEmbedding.generalizingMap
  have ep : (W.ι ∘ (p.resLE W O (by simp [O]))) = (fun x : O.toScheme ↦ p x.val) :=
    funext fun x ↦ p.coe_resLE_apply _ x
  rw [ep] at hcomp
  obtain ⟨t, ht, heq⟩ := hcomp (a := ⟨z, hz⟩) hy
  exact ⟨t.val, ht.map O.ι.continuous, heq⟩

end

variable {k : Type} [Field k] {U X Y : SmoothScheme k} (g : Generator U X) (h : Generator X Y)

/-- For composable generators on smooth separated finite type schemes over a field in
`Type`, each intersection component's generic point maps to that of the first presentation.
This uses `generalizingMap_of_finite_open_range` on the second presentation. -/
public theorem composition_genericPoint (z : irreducibleComponents (compositionScheme g h)) :
    (pullback.fst (leftInclusion g) (rightInclusion h) ≫ pullback.fst _ _) z.2.1.genericPoint =
      genericPoint g.presentation.scheme := by
  let b := h.presentation.inclusion ≫ pullback.fst X.scheme.hom Y.scheme.hom
  have hOpen : IsOpen (Set.range b) := by
    obtain ⟨x, hx⟩ := h.presentation.component
    rw [show Set.range b = connectedComponent x from hx,
      connectedComponent_eq_irreducibleComponent_of_smooth X.scheme.hom x]
    exact (isClopen_of_mem_irreducibleComponents_of_smooth X.scheme.hom
      (irreducibleComponent_mem_irreducibleComponents x)).isOpen
  have hft : LocallyOfFiniteType
      (g.presentation.inclusion ≫ pullback.snd U.scheme.hom X.scheme.hom) :=
    MorphismProperty.comp_mem @LocallyOfFiniteType _ _
      (inferInstanceAs (LocallyOfFiniteType g.presentation.inclusion))
      (inferInstanceAs (LocallyOfFiniteType (pullback.snd U.scheme.hom X.scheme.hom)))
  have hg := generalizingMap_of_finite_open_range X.scheme.hom (composition_isPullback g h) hOpen
  obtain ⟨t, ht, hte⟩ := hg (a := z.2.1.genericPoint) (genericPoint_specializes _)
  have he : t = z.2.1.genericPoint :=
    IsGenericPoint.eq (α := ↥(compositionScheme g h)) isGenericPoint_closure
      (Maximal.eq_of_subset (genericPoints.ofComponent z).2
        isIrreducible_singleton.closure ht.closure_subset)
  rw [he] at hte
  exact hte

end MathlibExt.AlgebraicGeometry.FiniteTransferCycleModels

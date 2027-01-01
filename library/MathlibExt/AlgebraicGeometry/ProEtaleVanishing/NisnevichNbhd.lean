/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.ProEtaleVanishing.Dimension

/-!
# Étale neighbourhoods of a point with the same residue field

An étale neighbourhood of a point `u` of an object `U` of the pro-étale site, given as an étale
algebra `E` over the functions of an affine open `V₀ ∋ u` with a point in the residue field at `u`.
-/

set_option backward.isDefEq.respectTransparency.types false

@[expose] public section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme Abelian
open TopologicalSpace

namespace MathlibExt.AlgebraicGeometry.ProEtaleVanishing

-- Elements of the residue field at a point of an affine scheme are quotients of values of global
-- functions.
theorem exists_eq_div_evaluation (Y : Scheme.{u}) [IsAffine Y] (y : Y) (c : Y.residueField y) :
    ∃ a s : Γ(Y, ⊤), Y.evaluation ⊤ y trivial s ≠ 0 ∧
      c = Y.evaluation ⊤ y trivial a / Y.evaluation ⊤ y trivial s := by
  let _ : Algebra Γ(Y, ⊤) (Y.presheaf.stalk y) :=
    TopCat.Presheaf.algebra_section_stalk Y.presheaf ⟨y, trivial⟩
  have hloc := (isAffineOpen_top Y).isLocalization_stalk ⟨y, trivial⟩
  obtain ⟨t, rfl⟩ := IsLocalRing.residue_surjective c
  obtain ⟨⟨a, ⟨s, hs⟩⟩, rfl⟩ := IsLocalization.mk'_surjective
    ((isAffineOpen_top Y).primeIdealOf ⟨y, trivial⟩).asIdeal.primeCompl t
  have hs' : algebraMap Γ(Y, ⊤) (Y.presheaf.stalk y) s ∉ IsLocalRing.maximalIdeal _ := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not]
    exact IsLocalization.map_units _ (⟨s, hs⟩ : ((isAffineOpen_top Y).primeIdealOf
      ⟨y, trivial⟩).asIdeal.primeCompl)
  have he : ∀ r : Γ(Y, ⊤), Y.evaluation ⊤ y trivial r =
      IsLocalRing.residue _ (algebraMap Γ(Y, ⊤) (Y.presheaf.stalk y) r) := fun r ↦ rfl
  have hs0 : Y.evaluation ⊤ y trivial s ≠ 0 := fun h0 ↦
    hs' ((IsLocalRing.residue_eq_zero_iff _).1 ((he s).symm.trans h0))
  refine ⟨a, s, hs0, ?_⟩
  rw [eq_div_iff hs0, he, he]
  have h1 := congrArg (IsLocalRing.residue (Y.presheaf.stalk y))
    (IsLocalization.mk'_spec (Y.presheaf.stalk y) a
      (⟨s, hs⟩ : ((isAffineOpen_top Y).primeIdealOf ⟨y, trivial⟩).asIdeal.primeCompl))
  rw [map_mul] at h1
  exact h1

-- A ring endomorphism of the residue field of an affine scheme fixing the values of global
-- functions is the identity.
theorem eq_id_of_evaluation (Y : Scheme.{u}) [IsAffine Y] (y : Y)
    (σ : Y.residueField y →+* Y.residueField y)
    (h : ∀ a : Γ(Y, ⊤), σ (Y.evaluation ⊤ y trivial a) = Y.evaluation ⊤ y trivial a) :
    σ = RingHom.id _ := by
  ext c
  obtain ⟨a, s, hs, rfl⟩ := exists_eq_div_evaluation Y y c
  rw [map_div₀, h, h]
  rfl

-- A ring map of fields with a left inverse is bijective.
theorem bijective_of_comp_eq_id {K L : Type*} [Field K] [Field L] (f : K →+* L) (g : L →+* K)
    (h : g.comp f = RingHom.id K) : Function.Bijective f := by
  refine ⟨f.injective, fun y ↦ ⟨g y, g.injective ?_⟩⟩
  exact RingHom.congr_fun h (g y)

variable {k : Type u} [Field k] {X : Over (Spec (.of k))}

-- The residue field at a point of an open subobject.
abbrev resField (U : X.left.ProEt) (V₀ : ((toScheme X.left).obj U).Opens)
    (u : (toScheme X.left).obj U) (hu : u ∈ V₀) : Type u :=
  ((toScheme X.left).obj (restrictObj U V₀)).residueField ⟨u, hu⟩

noncomputable instance instAlgebraResField (U : X.left.ProEt) (V₀ : ((toScheme X.left).obj U).Opens)
    (u : (toScheme X.left).obj U) (hu : u ∈ V₀) :
    Algebra (functions (restrictObj U V₀)) (resField U V₀ u hu) :=
  (((toScheme X.left).obj (restrictObj U V₀)).evaluation ⊤ ⟨u, hu⟩ trivial).hom.toAlgebra

variable {U : X.left.ProEt} {V₀ : ((toScheme X.left).obj U).Opens} (hV₀ : IsAffineOpen V₀)
  {u : (toScheme X.left).obj U} {hu : u ∈ V₀}
  (E : EtaleNbhd (functions (restrictObj U V₀)) (resField U V₀ u hu))

-- The étale neighbourhood, as an object.
noncomputable abbrev nbhdObj : X.left.ProEt :=
  specObj (restrictObj U V₀) hV₀ E.ring inferInstance

-- The étale neighbourhood, as a morphism to `U`.
noncomputable abbrev nbhdMap : nbhdObj hV₀ E ⟶ U :=
  specι (restrictObj U V₀) hV₀ E.ring inferInstance ≫ restrictι U V₀

-- The point of the étale neighbourhood.
noncomputable abbrev nbhdPt : (toScheme X.left).obj (nbhdObj hV₀ E) :=
  (⟨RingHom.ker E.point.toRingHom, RingHom.ker_isPrime _⟩ : PrimeSpectrum E.ring)

theorem good_nbhdObj (hU : Good X U) : Good X (nbhdObj hV₀ E) := by
  have h1 : Etale (U.hom : (toScheme X.left).obj U ⟶ X.left) := hU.1
  have h2 := etale_specTo (restrictObj U V₀) hV₀ E.ring
  refine ⟨?_, inferInstanceAs (CompactSpace (Spec (CommRingCat.of E.ring)))⟩
  have h3 : Etale (V₀.ι ≫ (U.hom : (toScheme X.left).obj U ⟶ X.left)) :=
    MorphismProperty.comp_mem @Etale _ _ inferInstance h1
  exact MorphismProperty.comp_mem @Etale _ _ h2 h3

theorem specTo_nbhdPt : specTo (restrictObj U V₀) hV₀
    (CommRingCat.ofHom (algebraMap (functions (restrictObj U V₀)) E.ring)) (nbhdPt hV₀ E) =
      ⟨u, hu⟩ := by
  refine specTo_apply_eq (restrictObj U V₀) hV₀ _ _ _ fun r ↦ ?_
  change E.point (algebraMap _ E.ring r) = 0 ↔ _
  rw [E.point.commutes, evalAt, RingHom.comp_apply,
    map_eq_zero_iff _ (algebraMap (resField U V₀ u hu) _).injective]
  rfl

theorem map_nbhdPt : (toScheme X.left).map (nbhdMap hV₀ E) (nbhdPt hV₀ E) = u := by
  rw [Functor.map_comp, Scheme.Hom.comp_apply]
  change V₀.ι (specTo (restrictObj U V₀) hV₀ _ (nbhdPt hV₀ E)) = u
  exact (congrArg V₀.ι (specTo_nbhdPt hV₀ E)).trans rfl

theorem etale_nbhdMap : Etale ((toScheme X.left).map (nbhdMap hV₀ E)) := by
  have h2 := etale_specTo (restrictObj U V₀) hV₀ E.ring
  have h3 : Etale V₀.ι := inferInstance
  rw [Functor.map_comp]
  exact MorphismProperty.comp_mem @Etale _ _ h2 h3

theorem trdegAt_nbhdPt : trdegAt X (nbhdObj hV₀ E) (nbhdPt hV₀ E) = trdegAt X U u := by
  have h1 := etale_nbhdMap hV₀ E
  let _ := (((toScheme X.left).map (nbhdMap hV₀ E)).residueFieldMap (nbhdPt hV₀ E)).hom.toAlgebra
  have h3 : Algebra.IsAlgebraic (((toScheme X.left).obj U).residueField
      (((toScheme X.left).map (nbhdMap hV₀ E)) (nbhdPt hV₀ E)))
      (((toScheme X.left).obj (nbhdObj hV₀ E)).residueField (nbhdPt hV₀ E)) :=
    Algebra.IsSeparable.isAlgebraic _ _
  exact (trdegAt_eq_of_isAlgebraic (nbhdMap hV₀ E) (nbhdPt hV₀ E) h3).trans
    (congrArg (trdegAt X U) (map_nbhdPt hV₀ E))

end MathlibExt.AlgebraicGeometry.ProEtaleVanishing

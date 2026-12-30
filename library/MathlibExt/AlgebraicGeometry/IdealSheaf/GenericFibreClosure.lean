/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import Mathlib.RingTheory.Localization.Basic

/-!
# The generic fibre of a scheme theoretic closure

Let `R` be a commutative ring with total ring of fractions `K` (for example, a domain with
fraction field `K`), let `𝒳` be a scheme over `Spec R` with generic fibre
`𝒳_K = 𝒳 ×_{Spec R} Spec K` and projection `j : 𝒳_K ⟶ 𝒳`, and let `F` be a closed subscheme of
`𝒳_K` (an ideal sheaf `I`). The morphism `F ⟶ 𝒳` is automatically quasi-compact, as the
composite of a closed immersion and the base change of the affine morphism `Spec K ⟶ Spec R`. The
scheme theoretic image `𝒦` of `F ⟶ 𝒳` has generic fibre `j⁻¹ 𝒦 = F`
(`AlgebraicGeometry.Scheme.IdealSheafData.comap_ker_subschemeι_comp_pullbackFst_of_isFractionRing`).

This follows from the case of a flat monomorphism `j`
(`AlgebraicGeometry.Scheme.IdealSheafData.comap_ker_subschemeι_comp_of_flat_of_mono`): the map
`F ⟶ j⁻¹ 𝒦` is the base change of the scheme theoretically dominant map `F ⟶ 𝒦` along the flat
map `j⁻¹ 𝒦 ⟶ 𝒦`, as `j` is a monomorphism, so it is scheme theoretically dominant
(`AlgebraicGeometry.IsSchemeTheoreticallyDominant.of_isPullback`), and the closed subschemes `F` and
`j⁻¹ 𝒦` of `𝒳_K` agree. The projection `j` is flat and a monomorphism because `R ⟶ K` is a
localization.

## Main results

* `AlgebraicGeometry.Scheme.Hom.isSchemeTheoreticallyDominant_toImage`: every morphism of schemes
  is scheme theoretically dominant onto its scheme theoretic image (quasi-compactness is not
  needed; quasi-compact morphisms are a special case).
* `AlgebraicGeometry.Scheme.IdealSheafData.comap_ker_subschemeι_comp_of_flat_of_mono`: for a flat
  monomorphism `f : X ⟶ Y` and a closed subscheme of `X` quasi-compact over `Y`, the preimage under
  `f` of its scheme theoretic image in `Y` is the closed subscheme itself.
* `AlgebraicGeometry.Scheme.IdealSheafData.comap_ker_subschemeι_comp_pullbackFst_of_isFractionRing`:
  the generic fibre of the scheme theoretic closure of a closed subscheme of the generic fibre.

## References

* The Stacks Project, Lemma 29.26.16 (Tag 081I): for a flat morphism `f : X → Y` and a
  quasi-compact morphism `g : V → Y` with scheme theoretic image `Z`, the scheme theoretic image of
  `V ×_Y X → X` is `f⁻¹ Z`. The results here are the case where `f` is a monomorphism and `g`
  factors through `f` by a closed immersion.
* The Stacks Project, Lemma 29.26.15 (Tag 081H): scheme theoretic density is preserved by flat
  pullback; Mathlib's `AlgebraicGeometry.IsSchemeTheoreticallyDominant.of_isPullback` is the form
  used.
-/

@[expose] public section

open CategoryTheory Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- A morphism of schemes is scheme theoretically dominant onto its scheme theoretic image: the
kernel of `f.toImage` is zero. No quasi-compactness is assumed; the quasi-compact case, where the
kernel is computed affine-locally, is a special case. -/
instance Scheme.Hom.isSchemeTheoreticallyDominant_toImage {X Y : Scheme.{u}} (f : X ⟶ Y) :
    IsSchemeTheoreticallyDominant f.toImage := by
  refine ⟨Scheme.IdealSheafData.ext_of_iSup_eq_top
    (fun U : Y.affineOpens ↦ ⟨f.imageι ⁻¹ᵁ U, U.2.preimage f.imageι⟩) ?_ fun U ↦ ?_⟩
  · have hY : ⨆ U : Y.affineOpens, (U : Y.Opens) = ⊤ := by
      refine eq_top_iff.mpr fun y _ ↦ ?_
      obtain ⟨_, ⟨V, hV, rfl⟩, hyV, -⟩ :=
        Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ y) isOpen_univ
      exact Opens.mem_iSup.mpr ⟨⟨V, hV⟩, hyV⟩
    change ⨆ U : Y.affineOpens, f.imageι ⁻¹ᵁ (U : Y.Opens) = ⊤
    rw [← Scheme.Hom.preimage_iSup, hY, Scheme.Hom.preimage_top]
  · have h1 : (f.toImage.ker.map f.imageι).ideal U = f.ker.ideal U := by
      rw [Scheme.IdealSheafData.map_ker, Scheme.Hom.toImage_imageι]
    rw [Scheme.IdealSheafData.ideal_map_of_isAffineHom, ← f.ker.ker_subschemeι_app U,
      RingHom.ker_eq_comap_bot] at h1
    rw [Scheme.IdealSheafData.ideal_bot, Pi.bot_apply]
    exact Ideal.comap_injective_of_surjective _ (f.ker.subschemeι_app_surjective U) h1

/-- Let `f : X ⟶ Y` be a flat monomorphism of schemes and `I` an ideal sheaf on `X` whose closed
subscheme is quasi-compact over `Y`. Then the preimage under `f` of the scheme theoretic image of
`I.subscheme ⟶ Y` is the closed subscheme cut out by `I`.

This is the case of The Stacks Project, Lemma 29.26.16 (Tag 081I), where the flat morphism is a
monomorphism and the quasi-compact morphism factors through it by a closed immersion. -/
theorem Scheme.IdealSheafData.comap_ker_subschemeι_comp_of_flat_of_mono {X Y : Scheme.{u}}
    (f : X ⟶ Y) [Flat f] [Mono f] (I : X.IdealSheafData) [QuasiCompact (I.subschemeι ≫ f)] :
    (I.subschemeι ≫ f).ker.comap f = I := by
  set g := I.subschemeι ≫ f
  let m : I.subscheme ⟶ pullback f g.imageι :=
    pullback.lift I.subschemeι g.toImage (by rw [g.toImage_imageι])
  have hm : IsPullback (𝟙 _) m g.toImage (pullback.snd f g.imageι) := by
    refine IsPullback.mk' (by simp [m]) (fun T φ φ' h _ ↦ by simpa using h) fun T a b hab ↦ ?_
    refine ⟨a, Category.comp_id a, ?_⟩
    apply pullback.hom_ext
    · have h1 : a ≫ m ≫ pullback.fst f g.imageι ≫ f = a ≫ g.toImage ≫ g.imageι := by
        rw [g.toImage_imageι]
        simp [m, g]
      rw [← cancel_mono f]
      simp only [Category.assoc]
      rw [h1, pullback.condition, reassoc_of% hab]
    · rw [Category.assoc, pullback.lift_snd, hab]
  have : IsSchemeTheoreticallyDominant m := IsSchemeTheoreticallyDominant.of_isPullback hm
  change (pullback.fst f g.imageι).ker = I
  rw [← Scheme.IdealSheafData.map_bot, ← m.ker_eq_bot, Scheme.IdealSheafData.map_ker,
    pullback.lift_fst, Scheme.IdealSheafData.ker_subschemeι]

/-- **The generic fibre of the scheme theoretic closure of a closed subscheme of the generic
fibre.** Let `R` be a commutative ring with total ring of fractions `K`, `p : 𝒳 ⟶ Spec R` a scheme
over `Spec R` with generic fibre `𝒳_K = 𝒳 ×_{Spec R} Spec K` and projection
`j = pullback.fst p _ : 𝒳_K ⟶ 𝒳`, and `F` a closed subscheme of `𝒳_K`, cut out by the ideal sheaf
`I`. The morphism `F ⟶ 𝒳` is automatically quasi-compact, as the composite of a closed immersion
and the base change of the affine morphism `Spec K ⟶ Spec R`, so no quasi-compactness is assumed.
Let `𝒦` be the scheme theoretic image of `F ⟶ 𝒳`, cut out by the kernel
`(I.subschemeι ≫ j).ker`. Then the generic fibre `𝒦_K = j⁻¹ 𝒦` of `𝒦`, the closed subscheme of
`𝒳_K` cut out by `(I.subschemeι ≫ j).ker.comap j`, is `F`. The case of a domain `R` with fraction
field `K` is a special case.

The Stacks Project, Lemma 29.26.16 (Tag 081I), applied to the flat morphism `j`, which is moreover
a monomorphism. -/
theorem Scheme.IdealSheafData.comap_ker_subschemeι_comp_pullbackFst_of_isFractionRing
    {R K : Type u} [CommRing R] [CommRing K] [Algebra R K] [IsFractionRing R K]
    {𝒳 : Scheme.{u}} (p : 𝒳 ⟶ Spec (.of R))
    (I : (pullback p (Spec.map (CommRingCat.ofHom (algebraMap R K)))).IdealSheafData) :
    (I.subschemeι ≫ pullback.fst p (Spec.map (CommRingCat.ofHom (algebraMap R K)))).ker.comap
      (pullback.fst p (Spec.map (CommRingCat.ofHom (algebraMap R K)))) = I := by
  have : Module.Flat R K := IsLocalization.flat K (nonZeroDivisors R)
  have : Flat (Spec.map (CommRingCat.ofHom (algebraMap R K))) := by
    rw [Flat.SpecMap_iff, CommRingCat.hom_ofHom, RingHom.flat_algebraMap_iff]
    infer_instance
  have : Epi (CommRingCat.ofHom (algebraMap R K)) := IsLocalization.epi (nonZeroDivisors R) K
  have : Mono (Spec.map (CommRingCat.ofHom (algebraMap R K))) := by
    have h := Scheme.Spec.map_mono (CommRingCat.ofHom (algebraMap R K)).op
    rw [Scheme.Spec_map, Quiver.Hom.unop_op] at h
    exact h
  have : QuasiCompact (I.subschemeι ≫ pullback.fst p
      (Spec.map (CommRingCat.ofHom (algebraMap R K)))) := inferInstance
  exact comap_ker_subschemeι_comp_of_flat_of_mono _ I

end AlgebraicGeometry

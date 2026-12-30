/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.NumberTheory.NumberField.Basic
public import MathlibExt.AlgebraicGeometry.IdealSheaf.GenericFibreClosure
public import MathlibExt.AlgebraicGeometry.IdealSheaf.ReducedImage
public import MathlibExt.AlgebraicGeometry.Morphisms.Finite.ClosedCover
public import MathlibExt.AlgebraicGeometry.Morphisms.FlatDedekind

/-!
# The scheme theoretic closure of finitely many rational points

Let `K` be a number field, `p : 𝒳 ⟶ Spec 𝓞 K` a separated morphism locally of finite type, and
`P j : Spec K ⟶ 𝒳_K`, for `j` in a finite index type, points of the generic fibre
`𝒳_K = 𝒳 ×_{Spec 𝓞 K} Spec K` that extend to morphisms `ε j : Spec 𝓞 K ⟶ 𝒳`. Let `F` be the
reduced closed subscheme of `𝒳_K` with points the `P j`. Then the scheme theoretic closure `𝒦` of
`F` in `𝒳` is finite and flat over `𝓞 K`, its generic fibre is `F`, and as a set it is the union of
the images of the `ε j` (`AlgebraicGeometry.isFinite_and_flat_image_of_sections`). Neither
quasi-compactness of `p` nor `ε j ≫ p = 𝟙` is assumed. The case where `p` is of finite type and
the `ε j` are sections of `p`, so that the `P j` are `K`-points, is a special case.

The proof assembles five steps. Each `ε j ≫ p` is an automorphism of `Spec 𝓞 K`: on `Spec K` it
restricts to `P j ≫ pullback.snd`, the spectrum of a field endomorphism of `K`, which is bijective
as `K` is finite dimensional over `ℚ`. So, as for a section of a separated morphism, `ε j` is a
closed immersion (`AlgebraicGeometry.IsClosedImmersion.of_comp`), and the image of `ε j` is closed;
it is the closure of the point `P j`, as the generic point of `Spec 𝓞 K` is dense. The scheme
theoretic image of the reduced scheme `F` is reduced, with underlying set the closure of the image
of `F` (`AlgebraicGeometry.Scheme.Hom.isReduced_image_and_range_imageι_and_ker_eq_vanishingIdeal`),
that is the union of the images of the `ε j`. The `ε j` factor through `𝒦` by closed immersions
covering it, each finite over `𝓞 K`; in particular `𝒦` is quasi-compact, and it is finite over `𝓞 K`
(`AlgebraicGeometry.IsFinite.of_isClosedImmersion_cover`). Its irreducible components are the images
of the `ε j`, whose generic points lie over the generic point of `Spec 𝓞 K`, so the reduced
scheme `𝒦` is flat over the Dedekind domain `𝓞 K`
(`AlgebraicGeometry.Flat.of_isFinite_of_isReduced_of_isDedekindDomain_of_dominantComponents`). Its
generic fibre is `F`, as the scheme theoretic image commutes with the flat base change `𝒳_K ⟶ 𝒳`
(`AlgebraicGeometry.Scheme.IdealSheafData.comap_ker_subschemeι_comp_pullbackFst_of_isFractionRing`).

## References

* F. Pazuki, *Theta height and Faltings height*, Bull. Soc. Math. France 140 (2012), 19–49,
  <https://doi.org/10.24033/bsmf.2623>, arXiv:0907.1458v2, Definition 3.1, p. 11: the subscheme
  `𝒦`, flat and finite over `Spec(𝒪_K)`, used there.
* The Stacks Project, Lemma 26.21.11 (Tag 01KT): a section of a separated morphism is a closed
  immersion.
* The Stacks Project, Lemma 29.6.3 (Tag 01R8) and Lemma 29.6.7 (Tag 056B): the scheme theoretic
  image of a reduced scheme is the reduced induced scheme structure on the closure of the image.
* The Stacks Project, Lemma 29.42.9 (Tag 03GN) and Lemma 30.21.1 (Tag 02OG): finiteness of a
  scheme covered by finitely many closed subschemes finite over the base.
* The Stacks Project, Lemma 15.22.11 (Tag 0AUW), (1): over a Dedekind domain a module is flat if and
  only if it is torsion free.
* The Stacks Project, Lemma 29.26.16 (Tag 081I): the scheme theoretic image of a quasi-compact
  morphism commutes with flat base change.
-/

@[expose] public section

open CategoryTheory Limits NumberField

universe u v

namespace AlgebraicGeometry

/-- **The scheme theoretic closure of finitely many rational points.** Let `K` be a number field
with ring of integers `𝓞 K`, and `p : 𝒳 ⟶ Spec 𝓞 K` a separated morphism locally of finite
type. Write `𝒳_K = 𝒳 ×_{Spec 𝓞 K} Spec K` for the generic fibre and `j = pullback.fst : 𝒳_K ⟶ 𝒳`
for its projection. Let `P i : Spec K ⟶ 𝒳_K`, for `i` in a finite index type `ι`, be points of the
generic fibre that extend to morphisms `ε i : Spec 𝓞 K ⟶ 𝒳` (`P i ≫ j = Spec K ⟶ Spec 𝓞 K ⟶ 𝒳`).
Neither quasi-compactness of `p` nor `ε i ≫ p = 𝟙` is assumed: `ε i ≫ p` restricts on `Spec K` to
`P i ≫ pullback.snd`, the spectrum of a field endomorphism of `K`, hence of an automorphism, so
`ε i ≫ p` is an automorphism of `Spec 𝓞 K`. When the `ε i` are sections of `p`, `ε i ≫ p = 𝟙`,
each `P i` is a `K`-point, `P i ≫ pullback.snd = 𝟙`, as `Spec K ⟶ Spec 𝓞 K` is a monomorphism;
the case with `p` of finite type and the `ε i` sections of `p` is a special case. Let `F`
be the reduced closed subscheme of `𝒳_K` with points the `P i`: an ideal sheaf on `𝒳_K` whose
closed subscheme is reduced with underlying set the union of the images of the `P i`. These two
conditions pin `F` down, as a reduced closed subscheme is determined by its underlying set. Let `𝒦`
be the scheme theoretic closure of `F` in `𝒳`, the scheme theoretic image of `F ⟶ 𝒳_K ⟶ 𝒳`, with
closed immersion `(F.subschemeι ≫ j).imageι : 𝒦 ⟶ 𝒳`. Then:

* `𝒦` is finite over `𝓞 K`;
* `𝒦` is flat over `𝓞 K`;
* the generic fibre of `𝒦` is `F`: the preimage `j⁻¹ 𝒦`, the closed subscheme of `𝒳_K` cut out by
  the ideal sheaf `(F.subschemeι ≫ j).ker.comap j`, is `F`;
* as a set, `𝒦` is the union of the images of the `ε i`.

F. Pazuki, *Theta height and Faltings height*, arXiv:0907.1458v2, Definition 3.1, p. 11, for the
subscheme `𝒦`, in the special case of sections `ε i` of a separated morphism `p` of finite type;
the steps follow The Stacks Project, Lemma 26.21.11 (Tag 01KT), Lemma 29.6.7
(Tag 056B), Lemmas 29.42.9 (Tag 03GN) and 30.21.1 (Tag 02OG), Lemma 15.22.11 (Tag 0AUW) and
Lemma 29.26.16 (Tag 081I). -/
theorem isFinite_and_flat_image_of_sections {K : Type u} [Field K] [NumberField K]
    {𝒳 : Scheme.{u}} (p : 𝒳 ⟶ Spec (.of (𝓞 K))) [IsSeparated p] [LocallyOfFiniteType p]
    {ι : Type v} [Finite ι]
    (P : ι → (Spec (.of K) ⟶ pullback p (Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) K)))))
    (ε : ι → (Spec (.of (𝓞 K)) ⟶ 𝒳))
    (hPε : ∀ i, P i ≫ pullback.fst p (Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) K))) =
      Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) K)) ≫ ε i)
    (F : (pullback p (Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) K)))).IdealSheafData)
    [IsReduced F.subscheme] (hF : Set.range F.subschemeι = ⋃ i, Set.range (P i)) :
    IsFinite ((F.subschemeι ≫
        pullback.fst p (Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) K)))).imageι ≫ p) ∧
      Flat ((F.subschemeι ≫
        pullback.fst p (Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) K)))).imageι ≫ p) ∧
      (F.subschemeι ≫ pullback.fst p (Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) K)))).ker.comap
        (pullback.fst p (Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) K)))) = F ∧
      Set.range (F.subschemeι ≫
        pullback.fst p (Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) K)))).imageι =
        ⋃ i, Set.range (ε i) := by
  set g := F.subschemeι ≫ pullback.fst p (Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) K)))
  have range_comp {A B C : Scheme.{u}} (a : A ⟶ B) (b : B ⟶ C) :
      Set.range (a ≫ b) = b '' Set.range a := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨a y, ⟨y, rfl⟩, (Scheme.Hom.comp_apply a b y).symm⟩
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
      exact ⟨y, Scheme.Hom.comp_apply a b y⟩
  -- Step 1: each `ε i ≫ p` is an automorphism of `Spec 𝓞 K`, so the `ε i` are closed immersions.
  -- An endomorphism of `Spec 𝓞 K` that restricts to an endomorphism of `Spec K` is an isomorphism,
  -- as a field endomorphism of the number field `K` is bijective and its inverse preserves `𝓞 K`.
  have isIso_of_generic (f : Spec (.of (𝓞 K)) ⟶ Spec (.of (𝓞 K)))
      (s : Spec (.of K) ⟶ Spec (.of K))
      (h : Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) K)) ≫ f =
        s ≫ Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) K))) : IsIso f := by
    rw [← Spec.map_preimage f, ← Spec.map_preimage s, ← Spec.map_comp, ← Spec.map_comp] at h
    have h' := Spec.map_injective h
    set φ := Spec.preimage f
    set σ := Spec.preimage s
    have key : ∀ x : 𝓞 K, σ.hom (algebraMap (𝓞 K) K x) = algebraMap (𝓞 K) K (φ.hom x) :=
      fun x ↦ by
        have := congrArg (fun g ↦ g.hom x) h'
        simpa using this.symm
    let σl : K →ₗ[ℚ] K :=
      { toFun := σ.hom
        map_add' := map_add σ.hom
        map_smul' := fun q x ↦ by simp [Rat.smul_def, map_mul, map_ratCast] }
    have hσinj : Function.Injective σ.hom := σ.hom.injective
    have hσ : Function.Bijective σ.hom :=
      ⟨hσinj, (LinearMap.injective_iff_surjective (f := σl)).mp hσinj⟩
    have hφ : Function.Bijective φ.hom := by
      constructor
      · intro x y hxy
        apply IsFractionRing.injective (𝓞 K) K
        apply hσinj
        rw [key, key, hxy]
      · intro y
        obtain ⟨z, hz⟩ := hσ.2 (algebraMap (𝓞 K) K y)
        let e := RingEquiv.ofBijective σ.hom hσ
        have hze : z = e.symm (algebraMap (𝓞 K) K y) := by
          apply e.injective
          rw [RingEquiv.apply_symm_apply]
          exact hz
        have hzint : _root_.IsIntegral ℤ z := by
          rw [hze]
          exact (RingOfIntegers.isIntegral_coe y).map e.symm.toRingHom.toIntAlgHom
        refine ⟨⟨z, hzint⟩, ?_⟩
        apply IsFractionRing.injective (𝓞 K) K
        exact (key ⟨z, hzint⟩).symm.trans hz
    have : IsIso φ := (ConcreteCategory.isIso_iff_bijective φ).mpr hφ
    rw [← Spec.map_preimage f]
    infer_instance
  -- By `hPε`, `ε i ≫ p` restricts on `Spec K` to `P i ≫ pullback.snd`.
  have hiso (i : ι) : IsIso (ε i ≫ p) := by
    refine isIso_of_generic (ε i ≫ p)
      (P i ≫ pullback.snd p (Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) K)))) ?_
    rw [← Category.assoc, ← hPε i, Category.assoc, pullback.condition, Category.assoc]
  have hεi (i : ι) : IsClosedImmersion (ε i) := by
    have : IsClosedImmersion (ε i ≫ p) := by have := hiso i; infer_instance
    exact IsClosedImmersion.of_comp (ε i) p
  -- The generic point of `Spec 𝓞 K` is dense.
  have hdense : DenseRange (Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) K))) :=
    (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical (algebraMap (𝓞 K) K)).mpr (by
      rw [(RingHom.injective_iff_ker_eq_bot _).mp (IsFractionRing.injective (𝓞 K) K)]
      exact bot_le)
  -- Step 2: `𝒦` is reduced, with underlying set the closure of the image of `F`.
  obtain ⟨-, hrange, -⟩ := g.isReduced_image_and_range_imageι_and_ker_eq_vanishingIdeal
  have hset : Set.range g.imageι = ⋃ i, Set.range (ε i) := by
    have hg : Set.range g =
        ⋃ i, ε i '' Set.range (Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) K))) := by
      rw [range_comp, hF, Set.image_iUnion]
      refine Set.iUnion_congr fun i ↦ ?_
      rw [← range_comp, hPε i, range_comp]
    rw [hrange, hg, closure_iUnion_of_finite]
    refine Set.iUnion_congr fun i ↦ ?_
    rw [(ε i).isClosedEmbedding.closure_image_eq, hdense.closure_range, Set.image_univ]
  -- The `ε i` factor through `𝒦`.
  choose e he using fun i ↦
    (IsClosedImmersion.existsUnique_comp_eq_of_range_subset_of_isReduced g.imageι (ε i)
      (hset ▸ Set.subset_iUnion (fun i ↦ Set.range (ε i)) i)).exists
  have hei (i : ι) : IsClosedImmersion (e i) := by
    have : IsClosedImmersion (e i ≫ g.imageι) := by rw [he i]; infer_instance
    exact IsClosedImmersion.of_comp (e i) g.imageι
  have hfin_e (i : ι) : IsFinite (e i ≫ g.imageι ≫ p) := by
    rw [← Category.assoc, he i]
    have := hiso i
    infer_instance
  have hcov : ⋃ i, Set.range (e i) = Set.univ := by
    refine Set.eq_univ_of_forall fun x ↦ ?_
    obtain ⟨i, y, hy⟩ := Set.mem_iUnion.mp (hset ▸ Set.mem_range_self x :
      g.imageι x ∈ ⋃ i, Set.range (ε i))
    refine Set.mem_iUnion.mpr ⟨i, y, g.imageι.isClosedEmbedding.injective ?_⟩
    rw [← Scheme.Hom.comp_apply, he i, hy]
  -- `𝒦 ⟶ Spec 𝓞 K` is quasi-compact, as `𝒦` is a finite union of compact images.
  have : QuasiCompact (g.imageι ≫ p) := by
    have : CompactSpace g.image := by
      refine isCompact_univ_iff.mp ?_
      rw [← hcov]
      exact isCompact_iUnion fun i ↦ isCompact_range (e i).isClosedEmbedding.continuous
    infer_instance
  -- Step 3: `𝒦` is finite over `𝓞 K`.
  have hfin : IsFinite (g.imageι ≫ p) := IsFinite.of_isClosedImmersion_cover _ e hcov
  -- Step 4: `𝒦` is flat over `𝓞 K`.
  have hdom : ∀ Z ∈ irreducibleComponents g.image, ∀ x : g.image, IsGenericPoint x Z →
      (g.imageι ≫ p) x = genericPoint (Spec (.of (𝓞 K))) := by
    intro Z hZ x hx
    obtain ⟨i, y, rfl⟩ := Set.mem_iUnion.mp (hcov ▸ Set.mem_univ x)
    have hclosed : IsClosed (Set.range (e i)) := (e i).isClosedEmbedding.isClosed_range
    have hgen : IsGenericPoint (e i (genericPoint (Spec (.of (𝓞 K))))) (Set.range (e i)) := by
      have h := (genericPoint_spec (Spec (.of (𝓞 K)))).image (e i).isClosedEmbedding.continuous
      rwa [Set.image_univ, hclosed.closure_eq] at h
    have hsub : Z ⊆ Set.range (e i) := by
      rw [← hx.def]
      exact closure_minimal (Set.singleton_subset_iff.mpr (Set.mem_range_self y)) hclosed
    have hirr : IsIrreducible (Set.range (e i)) := by
      rw [← Set.image_univ]
      exact (IrreducibleSpace.isIrreducible_univ _).image _
        (e i).isClosedEmbedding.continuous.continuousOn
    have hZeq : Z = Set.range (e i) := le_antisymm hsub (hZ.2 hirr hsub)
    rw [hZeq] at hx
    rw [hx.eq hgen, ← Scheme.Hom.comp_apply, ← Category.assoc, he i]
    -- The automorphism `ε i ≫ p` fixes the generic point.
    have := hiso i
    have h := (genericPoint_spec (Spec (.of (𝓞 K)))).image (ε i ≫ p).continuous
    rw [Set.image_univ_of_surjective (ε i ≫ p).surjective, closure_univ] at h
    exact h.eq (genericPoint_spec _)
  have hflat : Flat (g.imageι ≫ p) :=
    Flat.of_isFinite_of_isReduced_of_isDedekindDomain_of_dominantComponents _ hdom
  -- Step 5: the generic fibre of `𝒦` is `F`.
  exact ⟨hfin, hflat,
    Scheme.IdealSheafData.comap_ker_subschemeι_comp_pullbackFst_of_isFractionRing p F, hset⟩

end AlgebraicGeometry

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.IdealSheaf.ClosureOfRationalPoints

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry NumberField TopologicalSpace

universe u

-- The theorem for `m` points, indexed by `Fin m`.
example {K : Type u} [Field K] [NumberField K] {𝒳 : Scheme.{u}} (p : 𝒳 ⟶ Spec (.of (𝓞 K)))
    [IsSeparated p] [LocallyOfFiniteType p] [QuasiCompact p] {m : ℕ}
    (P : Fin m → (Spec (.of K) ⟶ pullback p (Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) K)))))
    (ε : Fin m → (Spec (.of (𝓞 K)) ⟶ 𝒳)) (hε : ∀ i, ε i ≫ p = 𝟙 _)
    (hPε : ∀ i, P i ≫ pullback.fst p (Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) K))) =
      Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) K)) ≫ ε i)
    (F : (pullback p (Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) K)))).IdealSheafData)
    [IsReduced F.subscheme] (hF : Set.range F.subschemeι = ⋃ i, Set.range (P i)) :
    IsFinite ((F.subschemeι ≫
        pullback.fst p (Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) K)))).imageι ≫ p) ∧
      Flat ((F.subschemeι ≫
        pullback.fst p (Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) K)))).imageι ≫ p) :=
  have h := isFinite_and_flat_image_of_sections p P ε hε hPε F hF
  ⟨h.1, h.2.1⟩

-- The points `P i` of the statement are `K`-points of the generic fibre: this follows from the
-- hypotheses, as `Spec K ⟶ Spec 𝓞 K` is a monomorphism.
example {K : Type u} [Field K] [NumberField K] {𝒳 : Scheme.{u}} (p : 𝒳 ⟶ Spec (.of (𝓞 K)))
    (P : Spec (.of K) ⟶ pullback p (Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) K))))
    (ε : Spec (.of (𝓞 K)) ⟶ 𝒳) (hε : ε ≫ p = 𝟙 _)
    (hPε : P ≫ pullback.fst p (Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) K))) =
      Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) K)) ≫ ε) :
    P ≫ pullback.snd p (Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) K))) = 𝟙 _ := by
  have : Epi (CommRingCat.ofHom (algebraMap (𝓞 K) K)) := IsLocalization.epi (nonZeroDivisors _) K
  have : Mono (Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) K))) := by
    have h := Scheme.Spec.map_mono (CommRingCat.ofHom (algebraMap (𝓞 K) K)).op
    rw [Scheme.Spec_map, Quiver.Hom.unop_op] at h
    exact h
  rw [← cancel_mono (Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) K))), Category.assoc,
    ← pullback.condition, reassoc_of% hPε, hε, Category.comp_id, Category.id_comp]

-- The hypotheses on `F` are satisfiable: the reduced induced closed subscheme on the union of the
-- images of `K`-points of the generic fibre, which is closed, satisfies them.
example {K : Type u} [Field K] [NumberField K] {𝒳 : Scheme.{u}} (p : 𝒳 ⟶ Spec (.of (𝓞 K)))
    [IsSeparated p] [LocallyOfFiniteType p] [QuasiCompact p] {m : ℕ}
    (P : Fin m → (Spec (.of K) ⟶ pullback p (Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) K)))))
    (hP : ∀ i, P i ≫ pullback.snd p (Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) K))) = 𝟙 _) :
    ∃ F : (pullback p (Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) K)))).IdealSheafData,
      IsReduced F.subscheme ∧ Set.range F.subschemeι = ⋃ i, Set.range (P i) := by
  have hcl : IsClosed (⋃ i, Set.range (P i)) := by
    refine isClosed_iUnion_of_finite fun i ↦ ?_
    have : IsClosedImmersion
        (P i ≫ pullback.snd p (Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) K)))) := by
      rw [hP i]
      infer_instance
    have := IsClosedImmersion.of_comp (P i)
      (pullback.snd p (Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) K))))
    exact (P i).isClosedEmbedding.isClosed_range
  exact ⟨Scheme.IdealSheafData.vanishingIdeal ⟨_, hcl⟩,
    Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal _,
    Scheme.IdealSheafData.range_subschemeι_vanishingIdeal _⟩

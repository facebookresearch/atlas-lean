/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.TildeVanishing

/-!
# Sheaves of modules on a scheme covered by two open subschemes

Let `i : U ⟶ X` and `j : V ⟶ X` be open immersions whose images cover the scheme `X`. A map of
sheaves of modules on `X` is an isomorphism if its restrictions to `U` and `V` are, and a complex of
three sheaves is short exact if its restrictions are. If `X` is locally Noetherian, then a sheaf is
zero or finitely presented if its restrictions are. The direct image along `i` of a sheaf on `U`
whose restriction to the intersection of `U` and `V` is zero restricts to zero on `V`.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory Limits TopologicalSpace Opposite

namespace AlgebraicGeometry.Scheme.Modules.Internal

variable {X U V W : Scheme.{u}} {i : U ⟶ X} {j : V ⟶ X} [IsOpenImmersion i] [IsOpenImmersion j]

private lemma restrict_comp_map_eq_zero {Y : Scheme.{u}} (g : Y ⟶ U) [IsOpenImmersion g]
    {B K : X.Modules} (b : B ⟶ K) (h : (restrictFunctor i).map b = 0) :
    (restrictFunctor (g ≫ i)).map b = 0 := by
  rw [← cancel_mono ((restrictFunctorComp g i).hom.app K), (restrictFunctorComp g i).hom.naturality,
    Functor.comp_map, h, Functor.map_zero, comp_zero, zero_comp]

private lemma exists_chart_map_eq_zero {B K : X.Modules} (b : B ⟶ K)
    (h : (restrictFunctor i).map b = 0) (u : U) :
    ∃ (R : CommRingCat.{u}) (f : Spec R ⟶ X) (_ : IsOpenImmersion f),
      i u ∈ f.opensRange ∧ (restrictFunctor f).map b = 0 := by
  obtain ⟨R, g, hg, ⟨y, rfl⟩, -⟩ :=
    Scheme.exists_affine_mem_range_and_range_subset (Opens.mem_top u)
  exact ⟨R, g ≫ i, inferInstance, ⟨y, Scheme.Hom.comp_apply _ _ _⟩,
    restrict_comp_map_eq_zero g b h⟩

variable (cover : Set.range i ∪ Set.range j = Set.univ)

include cover

/-- Let `i` and `j` be open immersions whose images cover `X`. A map of sheaves of modules on `X` is
zero if its restrictions along `i` and `j` are zero. -/
private lemma eq_zero_of_cover {B K : X.Modules} (b : B ⟶ K) (hi : (restrictFunctor i).map b = 0)
    (hj : (restrictFunctor j).map b = 0) : b = 0 := by
  refine eq_zero_of_charts b fun x => ?_
  rcases cover.ge (Set.mem_univ x) with ⟨y, rfl⟩ | ⟨y, rfl⟩
  exacts [exists_chart_map_eq_zero b hi y, exists_chart_map_eq_zero b hj y]

/-- Let `i` and `j` be open immersions whose images cover `X`. A sheaf of modules on `X` is zero if
its restrictions along `i` and `j` are zero. -/
private lemma isZero_of_cover {F : X.Modules} (hi : IsZero (F.restrict i))
    (hj : IsZero (F.restrict j)) : IsZero F :=
  (IsZero.iff_id_eq_zero F).mpr
    (eq_zero_of_cover cover _ (hi.eq_of_src _ _) (hj.eq_of_src _ _))

/-- Let `i` and `j` be open immersions whose images cover `X`. A map of sheaves of modules on `X` is
a monomorphism if its restrictions along `i` and `j` are monomorphisms. -/
private lemma mono_of_cover {B K : X.Modules} (b : B ⟶ K) (hi : Mono ((restrictFunctor i).map b))
    (hj : Mono ((restrictFunctor j).map b)) : Mono b := by
  refine Preadditive.mono_of_cancel_zero _ fun t ht => eq_zero_of_cover cover t ?_ ?_
  · rw [← cancel_mono ((restrictFunctor i).map b), ← Functor.map_comp, ht, Functor.map_zero,
      zero_comp]
  · rw [← cancel_mono ((restrictFunctor j).map b), ← Functor.map_comp, ht, Functor.map_zero,
      zero_comp]

/-- Let `i` and `j` be open immersions whose images cover `X`. A map of sheaves of modules on `X` is
an epimorphism if its restrictions along `i` and `j` are epimorphisms. -/
private lemma epi_of_cover {B K : X.Modules} (b : B ⟶ K) (hi : Epi ((restrictFunctor i).map b))
    (hj : Epi ((restrictFunctor j).map b)) : Epi b := by
  refine Preadditive.epi_of_cancel_zero _ fun t ht => eq_zero_of_cover cover t ?_ ?_
  · rw [← cancel_epi ((restrictFunctor i).map b), ← Functor.map_comp, ht, Functor.map_zero,
      comp_zero]
  · rw [← cancel_epi ((restrictFunctor j).map b), ← Functor.map_comp, ht, Functor.map_zero,
      comp_zero]

/-- Let `i` and `j` be open immersions whose images cover `X`. A map of sheaves of modules on `X` is
an isomorphism if its restrictions along `i` and `j` are isomorphisms. -/
lemma isIso_of_cover {B K : X.Modules} (b : B ⟶ K) (hi : IsIso ((restrictFunctor i).map b))
    (hj : IsIso ((restrictFunctor j).map b)) : IsIso b := by
  have := mono_of_cover cover b inferInstance inferInstance
  have := epi_of_cover cover b inferInstance inferInstance
  exact isIso_of_mono_of_epi b

/-- Let `i` and `j` be open immersions whose images cover `X`. A complex of three sheaves of modules
on `X` is short exact if its restrictions along `i` and `j` are short exact. -/
lemma shortExact_of_cover {S : ShortComplex X.Modules}
    (hi : (S.map (restrictFunctor i)).ShortExact) (hj : (S.map (restrictFunctor j)).ShortExact) :
    S.ShortExact := by
  have hf := mono_of_cover cover S.f hi.mono_f hj.mono_f
  have hg := epi_of_cover cover S.g hi.epi_g hj.epi_g
  refine .mk' (S.exact_iff_isZero_homology.mpr (isZero_of_cover cover ?_ ?_)) hf hg
  · exact ((ShortComplex.exact_iff_isZero_homology _).mp hi.exact).of_iso
      (S.mapHomologyIso (restrictFunctor i)).symm
  · exact ((ShortComplex.exact_iff_isZero_homology _).mp hj.exact).of_iso
      (S.mapHomologyIso (restrictFunctor j)).symm

omit cover in
private lemma exists_chart_isFGTilde {F : X.Modules} (h : ZeroOrFP (F.restrict i)) (u : U) :
    ∃ (R : CommRingCat.{u}) (f : Spec R ⟶ X) (_ : IsOpenImmersion f),
      i u ∈ f.opensRange ∧ IsFGTilde (F.restrict f) := by
  obtain ⟨O, hO, h⟩ := h.exists_nhd u
  obtain ⟨R, g, hg, ⟨y, rfl⟩, hle⟩ := Scheme.exists_affine_mem_range_and_range_subset hO
  exact ⟨R, g ≫ i, inferInstance, ⟨y, Scheme.Hom.comp_apply _ _ _⟩,
    (h g hle).of_iso ((restrictFunctorComp g i).app F).symm⟩

/-- Let `i` and `j` be open immersions whose images cover the locally Noetherian scheme `X`. A sheaf
of modules on `X` is zero or finitely presented if its restrictions along `i` and `j` are zero or
finitely presented. -/
lemma zeroOrFP_of_cover [IsLocallyNoetherian X] {F : X.Modules} (hi : ZeroOrFP (F.restrict i))
    (hj : ZeroOrFP (F.restrict j)) : ZeroOrFP F := by
  refine Or.inr (isFinitePresentation_of_charts _ fun x => ?_)
  rcases cover.ge (Set.mem_univ x) with ⟨y, rfl⟩ | ⟨y, rfl⟩
  exacts [exists_chart_isFGTilde hi y, exists_chart_isFGTilde hj y]

omit cover [IsOpenImmersion i]

/-- Let `i : U ⟶ X` be a morphism of schemes and `j : V ⟶ X` an open immersion, with pullback `W`,
and let `M` be a sheaf of modules on `U` whose restriction to `W` is zero. The restriction to `V` of
the direct image of `M` on `X` is zero. -/
lemma isZero_restrict_pushforward {p : W ⟶ U} {q : W ⟶ V} [IsOpenImmersion p]
    (square : IsPullback p q i j) {M : U.Modules} (hM : IsZero (M.restrict p)) :
    IsZero (((pushforward i).obj M).restrict j) := by
  have hM' : IsZero (M.restrict p.opensRange.ι) := by
    have h := ((restrictFunctor p.isoOpensRange.inv).map_isZero hM).of_iso
      ((restrictFunctorComp p.isoOpensRange.inv p).app M)
    exact h.of_iso ((restrictFunctorCongr p.isoOpensRange_inv_comp).app M).symm
  refine isZero_of_sections _ fun O => ?_
  refine subsingleton_sections_of_le hM' (i ⁻¹ᵁ (j ''ᵁ O)) ?_
  rintro y ⟨v, -, hv⟩
  obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := i) (g := j) y v hv.symm
  refine ⟨square.isoPullback.inv z, ?_⟩
  rw [← hz, ← Scheme.Hom.comp_apply, square.isoPullback_inv_fst]

end AlgebraicGeometry.Scheme.Modules.Internal

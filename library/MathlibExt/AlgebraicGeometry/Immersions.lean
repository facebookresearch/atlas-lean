/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`Theorems/Thm_AlgebraicGeometry_IsClosedImmersion_exists_iso_hom_comp_eq_
of_range_eq.lean`,
`P2M/Sol/S_AlgebraicGeometry_IsClosedImmersion_exists_iso_hom_comp_eq_of_range_eq.lean`,
`Theorems/Thm_AlgebraicGeometry_IsOpenImmersion_of_isClosedImmersion_of_flat_comp_of_etale.lean`,
`P2M/Sol/S_AlgebraicGeometry_IsOpenImmersion_of_isClosedImmersion_of_flat_comp_of_etale.lean`,
`Theorems/Thm_AlgebraicGeometry_isClosedImmersion_and_surjective_and_isProper_
of_isPullback_of_surjective.lean` and
`P2M/Sol/S_AlgebraicGeometry_isClosedImmersion_and_surjective_and_isProper_
of_isPullback_of_surjective.lean`
(https://github.com/anthropics/fermats-last-theorem):
Compared with the source files at commit
`6e837e75355538c7f80bab5b956861e86c4eacc2`.
Copyright 2026 Anthropic, PBC
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
The upstream NOTICE also credits:
Mathlib — https://github.com/leanprover-community/mathlib4
Copyright (c) the respective Mathlib authors, as recorded in the headers of the
Mathlib source files.
Released under the Apache License, Version 2.0.
The source is machine-generated proof code built around a proof-extraction
framework; the statements and proofs are reused here with that machinery
removed and the names restated in Mathlib style.
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Pullbacks

/-!
# Closed and open immersions

Two preimmersions with reduced sources and the same range are isomorphic (two
reduced closed immersions are a special case); a monomorphism whose composite with
a formally unramified morphism locally of finite type is flat and locally of
finite presentation is open (a closed immersion composed with an étale map is a
special case); closed immersions and surjectivity are stable under base change;
and separatedness and properness transfer along pullback squares whose base map
is a surjective preimmersion (equivalently, a surjective closed immersion), while
universal closedness transfers along pullback squares whose base map is surjective
and universally closed (surjective closed immersions are a special case).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

/-- Two preimmersions `f : A ⟶ X` and `g : B ⟶ X` with `A` and `B` reduced and the
same range are isomorphic over the target. Two reduced closed immersions are a special
case; the name records that case. -/
theorem AlgebraicGeometry.IsClosedImmersion.exists_iso_hom_comp_eq_of_range_eq
    {A B X : Scheme.{u}} (f : A ⟶ X) (g : B ⟶ X) [IsPreimmersion f]
    [IsPreimmersion g] [IsReduced A] [IsReduced B]
    (h : Set.range f.base = Set.range g.base) :
    ∃ e : A ≅ B, e.hom ≫ g = f := by
  have : Surjective (pullback.fst f g) := ⟨by
    rw [← Set.range_eq_univ, Scheme.Pullback.range_fst, ← h, Set.preimage_range]⟩
  have : Surjective (pullback.snd f g) := ⟨by
    rw [← Set.range_eq_univ, Scheme.Pullback.range_snd, h, Set.preimage_range]⟩
  have : IsClosedImmersion (pullback.fst f g) := .of_isPreimmersion _ (by
    rw [Set.range_eq_univ.mpr (pullback.fst f g).surjective]; exact isClosed_univ)
  have : IsClosedImmersion (pullback.snd f g) := .of_isPreimmersion _ (by
    rw [Set.range_eq_univ.mpr (pullback.snd f g).surjective]; exact isClosed_univ)
  have : IsIso (pullback.fst f g) := isIso_of_isClosedImmersion_of_surjective _
  have : IsIso (pullback.snd f g) := isIso_of_isClosedImmersion_of_surjective _
  refine ⟨(asIso (pullback.fst f g)).symm ≪≫ asIso (pullback.snd f g), ?_⟩
  simp only [Iso.trans_hom, Iso.symm_hom, asIso_inv, asIso_hom, Category.assoc]
  rw [IsIso.inv_comp_eq, pullback.condition]

/-- A monomorphism `i : Z ⟶ X` whose composite with a formally unramified morphism
`g : X ⟶ Y` locally of finite type is flat and locally of finite presentation is an open
immersion, and `i ≫ g` is étale. The case of a closed immersion `i` and an étale `g`,
which the name records, is a special case. -/
theorem AlgebraicGeometry.IsOpenImmersion.of_isClosedImmersion_of_flat_comp_of_etale
    {Z X Y : Scheme.{u}} (i : Z ⟶ X) (g : X ⟶ Y) [Mono i] [FormallyUnramified g]
    [LocallyOfFiniteType g] [Flat (i ≫ g)] [LocallyOfFinitePresentation (i ≫ g)] :
    IsOpenImmersion i ∧ Etale (i ≫ g) := by
  have hi : FormallyUnramified i := inferInstance
  have hig : FormallyUnramified (i ≫ g) := MorphismProperty.comp_mem _ i g hi ‹_›
  have het : Etale (i ≫ g) := Etale.of_formallyUnramified_of_flat (f := i ≫ g)
  have heti : Etale i := Etale.of_comp i g
  have hflat : Flat i := (Etale.iff_flat_and_formallyUnramified.mp heti).1
  have hlfp : LocallyOfFinitePresentation i :=
    (Etale.iff_flat_and_formallyUnramified.mp heti).2.2
  exact ⟨IsOpenImmersion.of_flat_of_mono i, het⟩

/-- Closed immersions transfer along pullback squares. -/
theorem AlgebraicGeometry.IsClosedImmersion.of_isPullback
    {S S₀ X X₀ : Scheme.{u}} (i : S₀ ⟶ S) [IsClosedImmersion i]
    {f : X ⟶ S} {f₀ : X₀ ⟶ S₀} {g : X₀ ⟶ X} (hg : IsPullback g f₀ f i) :
    IsClosedImmersion g :=
  MorphismProperty.of_isPullback (P := @IsClosedImmersion) hg.flip inferInstance

/-- Surjectivity transfers along pullback squares. -/
theorem AlgebraicGeometry.Surjective.of_isPullback
    {S S₀ X X₀ : Scheme.{u}} (i : S₀ ⟶ S) [Surjective i]
    {f : X ⟶ S} {f₀ : X₀ ⟶ S₀} {g : X₀ ⟶ X} (hg : IsPullback g f₀ f i) :
    Surjective g :=
  MorphismProperty.of_isPullback (P := @Surjective) hg.flip inferInstance

/-- Universal closedness transfers along a pullback square whose base map is
surjective and universally closed. Surjective closed immersions are a special
case. -/
theorem AlgebraicGeometry.UniversallyClosed.of_isPullback
    {S S₀ X X₀ : Scheme.{u}} (i : S₀ ⟶ S) [UniversallyClosed i] [Surjective i]
    {f : X ⟶ S} {f₀ : X₀ ⟶ S₀} {g : X₀ ⟶ X} (hg : IsPullback g f₀ f i)
    [UniversallyClosed f₀] : UniversallyClosed f := by
  have : Surjective g := Surjective.of_isPullback i hg
  have : UniversallyClosed (g ≫ f) := by rw [hg.w]; infer_instance
  exact UniversallyClosed.of_comp_surjective g f

/-- Separatedness transfers along a pullback square whose base map is a
surjective preimmersion. A surjective preimmersion has closed range, so it is a
closed immersion: this is the case of a surjective closed immersion. -/
theorem AlgebraicGeometry.IsSeparated.of_isPullback
    {S S₀ X X₀ : Scheme.{u}} (i : S₀ ⟶ S) [IsPreimmersion i] [Surjective i]
    {f : X ⟶ S} {f₀ : X₀ ⟶ S₀} {g : X₀ ⟶ X} (hg : IsPullback g f₀ f i)
    [IsSeparated f₀] : IsSeparated f := by
  have : IsClosedImmersion i := .of_isPreimmersion i (by
    rw [Set.range_eq_univ.mpr i.surjective]; exact isClosed_univ)
  have : Surjective g := Surjective.of_isPullback i hg
  have : IsClosedImmersion g := IsClosedImmersion.of_isPullback i hg
  have e₁ : f₀ ≫ i = g ≫ f := hg.w.symm
  let k : pullback (f₀ ≫ i) (f₀ ≫ i) ⟶ pullback f f :=
    pullback.map (f₀ ≫ i) (f₀ ≫ i) f f g g (𝟙 S) ((Category.comp_id _).trans e₁)
      ((Category.comp_id _).trans e₁)
  have : MorphismProperty.IsStableUnderComposition (P := @IsClosedImmersion) :=
    ⟨fun _ _ _ _ => inferInstance⟩
  have hk : IsClosedImmersion k :=
    MorphismProperty.pullbackMap (P := @IsClosedImmersion) ‹IsClosedImmersion g›
      ‹IsClosedImmersion g› e₁ e₁
  have hΔ₀ : IsClosedImmersion (pullback.diagonal (f₀ ≫ i)) := inferInstance
  have hcomp : g ≫ pullback.diagonal f = pullback.diagonal (f₀ ≫ i) ≫ k := by
    apply pullback.hom_ext
    · simp only [k, Category.assoc, pullback.lift_fst, pullback.diagonal_fst_assoc,
        pullback.diagonal_fst]
      rfl
    · simp only [k, Category.assoc, pullback.lift_snd, pullback.diagonal_snd_assoc,
        pullback.diagonal_snd]
      rfl
  have hclosedcomp : IsClosedImmersion (pullback.diagonal (f₀ ≫ i) ≫ k) := inferInstance
  have hrange : Set.range (pullback.diagonal f).base =
      Set.range (pullback.diagonal (f₀ ≫ i) ≫ k).base := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      obtain ⟨y₀, rfl⟩ := g.surjective y
      refine ⟨y₀, ?_⟩
      change (pullback.diagonal (f₀ ≫ i) ≫ k) y₀ = (g ≫ pullback.diagonal f) y₀
      rw [hcomp]
    · rintro ⟨y₀, rfl⟩
      refine ⟨g.base y₀, ?_⟩
      change (g ≫ pullback.diagonal f) y₀ = (pullback.diagonal (f₀ ≫ i) ≫ k) y₀
      rw [hcomp]
  have hclosed : IsClosed (Set.range (pullback.diagonal f).base) := by
    rw [hrange]
    exact hclosedcomp.isClosedEmbedding.isClosed_range
  exact ⟨IsClosedImmersion.of_isPreimmersion _ hclosed⟩

/-- Properness transfers along a pullback square whose base map is a
surjective preimmersion. A surjective preimmersion has closed range, so it is a
closed immersion: this is the case of a surjective closed immersion. -/
theorem AlgebraicGeometry.IsProper.of_isPullback
    {S S₀ X X₀ : Scheme.{u}} (i : S₀ ⟶ S) [IsPreimmersion i] [Surjective i]
    {f : X ⟶ S} {f₀ : X₀ ⟶ S₀} {g : X₀ ⟶ X} (hg : IsPullback g f₀ f i)
    [IsProper f₀] [LocallyOfFiniteType f] : IsProper f := by
  have : IsClosedImmersion i := .of_isPreimmersion i (by
    rw [Set.range_eq_univ.mpr i.surjective]; exact isClosed_univ)
  have := IsSeparated.of_isPullback i hg
  have := UniversallyClosed.of_isPullback i hg
  exact (isProper_iff f).mpr ⟨‹_›, ‹_›, ‹_›⟩

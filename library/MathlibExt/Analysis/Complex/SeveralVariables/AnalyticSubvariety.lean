/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.AnalyticCyclePairings
import MathlibExt.Analysis.Complex.SeveralVariables.Analytic

/-!
# Analytic subvarieties and local varieties

Both notions allow a different family of holomorphic equations at each point.
For a subvariety the equations must also exist at points of the ambient open set
outside the variety. This extra requirement is equivalent to relative closedness.
-/

@[expose] public section

open Set TopologicalSpace
open scoped Manifold ContDiff
open MathlibExt.AlgebraicGeometry.KahlerClassGeometry
open MathlibExt.AlgebraicGeometry.AnalyticCyclePairings

namespace MathlibExt.SeveralComplexVariables

variable {n : ℕ}

/-- On some open neighborhood of `p` inside `U`, membership in `X` is equivalent
to the vanishing of every member of a holomorphic family indexed by `ι`. -/
def HasLocalHolomorphicEquations (U X : Set (Coordinates n)) (p : Coordinates n)
    (ι : Type) : Prop :=
  ∃ W : Set (Coordinates n), IsOpen W ∧ p ∈ W ∧ W ⊆ U ∧
    ∃ f : ι → Coordinates n → ℂ, (∀ i, DifferentiableOn ℂ (f i) W) ∧
      ∀ z ∈ W, z ∈ X ↔ ∀ i, f i z = 0

/-- An analytic subvariety of an open set `U` in ℂⁿ is a subset cut out locally
by holomorphic equations at every point of `U`. Both the index type and the equations
may depend on the point.

Source: [Jiří Lebl, *Tasty Bits of Several Complex Variables* (v4.5, §6.5,
Definition 6.5.1, p. 182)][lebl2026scv] (not read; unverified). -/
def IsAnalyticSubvariety (U X : Set (Coordinates n)) : Prop :=
  IsOpen U ∧ X ⊆ U ∧ ∀ p ∈ U, ∃ ι : Type, HasLocalHolomorphicEquations U X p ι

/-- A local variety in an open set `U` is a subset `X` that admits local holomorphic
equations at every point of `X`. The family may depend on the point.

Source: [Jiří Lebl, *Tasty Bits of Several Complex Variables* (v4.5, §6.5, distinction
following Example 6.5.3, p. 183)][lebl2026scv] (not read; unverified). -/
def IsLocalVariety (U X : Set (Coordinates n)) : Prop :=
  IsOpen U ∧ X ⊆ U ∧ ∀ p ∈ X, ∃ ι : Type, HasLocalHolomorphicEquations U X p ι

/-- On an open set in ℂⁿ, the manifold predicate `IsAnalyticSet` on the restriction of
`X` is equivalent to having a finite family of local equations at each ambient point. -/
theorem isAnalyticSet_iff_finite_local_equations (U : Opens (Coordinates n))
    (X : Set (Coordinates n)) :
    IsAnalyticSet n U (Subtype.val ⁻¹' X) ↔
      ∀ p ∈ (U : Set (Coordinates n)), ∃ r : ℕ, HasLocalHolomorphicEquations U X p (Fin r) := by
  have chart (x : U) : ⇑(extChartAt 𝓘(ℂ, Coordinates n) x) = Subtype.val := by
    funext z
    simp [extChartAt, Opens.chartAt_eq]
  constructor
  · intro h p hp
    obtain ⟨W, hx, -, r, f, hf, hW⟩ := h ⟨p, hp⟩
    rw [chart] at hf hW
    refine ⟨r, Subtype.val '' (W : Set U), U.isOpen.isOpenMap_subtype_val _ W.isOpen,
      ⟨⟨p, hp⟩, hx, rfl⟩, ?_, f, fun i ↦ (hf i).differentiableOn (by simp), ?_⟩
    · rintro _ ⟨z, _, rfl⟩
      exact z.property
    · rintro _ ⟨z, hz, rfl⟩
      have hzero := Set.ext_iff.mp hW z
      exact ⟨fun hzX ↦ (hzero.mp ⟨hzX, hz⟩).2, fun hzf ↦ (hzero.mpr ⟨hz, hzf⟩).1⟩
  · intro h x
    obtain ⟨r, W, hW, hx, hWU, f, hf, hX⟩ := h x x.property
    let V : Opens U := ⟨Subtype.val ⁻¹' W, hW.preimage continuous_subtype_val⟩
    have himage : Subtype.val '' (V : Set U) = W := by
      ext z
      exact ⟨by rintro ⟨y, hy, rfl⟩; exact hy, fun hz ↦ ⟨⟨z, hWU hz⟩, hz, rfl⟩⟩
    refine ⟨V, hx, ?_, r, f, ?_, ?_⟩
    · simp [extChartAt, Opens.chartAt_eq]
    · rw [chart, himage]
      exact fun i ↦ contDiffOn_of_differentiableOn_of_isOpen hW (hf i)
    · rw [chart]
      ext z
      exact ⟨fun hz ↦ ⟨hz.2, (hX z hz.2).mp hz.1⟩, fun hz ↦ ⟨(hX z hz.1).mpr hz.2, hz.1⟩⟩

/-- An analytic set in the manifold sense on an open `U` gives an analytic subvariety of
`U` for any representative `X ⊆ U`, by `isAnalyticSet_iff_finite_local_equations`. -/
theorem isAnalyticSubvariety_of_isAnalyticSet {U : Opens (Coordinates n)}
    {X : Set (Coordinates n)} (hX : X ⊆ U) (h : IsAnalyticSet n U (Subtype.val ⁻¹' X)) :
    IsAnalyticSubvariety U X := by
  refine ⟨U.isOpen, hX, fun p hp ↦ ?_⟩
  obtain ⟨r, hr⟩ := (isAnalyticSet_iff_finite_local_equations U X).mp h p hp
  exact ⟨Fin r, hr⟩

/-- A subset of an open set is an analytic subvariety exactly when it is a local
variety closed relative to the ambient open set. -/
theorem isAnalyticSubvariety_iff (U X : Set (Coordinates n)) :
    IsAnalyticSubvariety U X ↔ IsLocalVariety U X ∧ IsOpen (U \ X) := by
  constructor
  · rintro ⟨hU, hX, h⟩
    refine ⟨⟨hU, hX, fun p hp ↦ h p (hX hp)⟩, ?_⟩
    apply isOpen_iff_forall_mem_open.mpr
    rintro p ⟨hp, hpX⟩
    obtain ⟨ι, W, hW, hpW, hWU, f, hf, hzero⟩ := h p hp
    obtain ⟨i, hi⟩ := not_forall.mp (mt (hzero p hpW).mpr hpX)
    refine ⟨W ∩ f i ⁻¹' {0}ᶜ, ?_,
      (hf i).continuousOn.isOpen_inter_preimage hW isClosed_singleton.isOpen_compl, hpW, hi⟩
    exact fun z hz ↦ ⟨hWU hz.1, fun hzX ↦ hz.2 ((hzero z hz.1).mp hzX i)⟩
  · rintro ⟨⟨hU, hX, h⟩, hopen⟩
    refine ⟨hU, hX, fun p hp ↦ ?_⟩
    by_cases hpX : p ∈ X
    · exact h p hpX
    refine ⟨Unit, U \ X, hopen, ⟨hp, hpX⟩, sdiff_subset, fun _ _ ↦ 1,
      fun _ ↦ differentiableOn_const _, ?_⟩
    intro z hz
    simp [hz.2]

/-- The punctured complex line is a local variety in the line but is not an analytic
subvariety of the line. -/
theorem puncturedLine_isLocalVariety_not_isAnalyticSubvariety :
    IsLocalVariety (univ : Set (Coordinates 1)) {0}ᶜ ∧
      ¬ IsAnalyticSubvariety (univ : Set (Coordinates 1)) {0}ᶜ := by
  constructor
  · refine ⟨isOpen_univ, subset_univ _, fun p hp ↦
      ⟨Unit, {0}ᶜ, isClosed_singleton.isOpen_compl, hp, subset_univ _, fun _ _ ↦ 0,
        fun _ ↦ differentiableOn_const _, ?_⟩⟩
    exact fun _ hz ↦ ⟨fun _ _ ↦ rfl, fun _ ↦ hz⟩
  · intro h
    have hopen := ((isAnalyticSubvariety_iff _ _).mp h).2
    exact not_isOpen_singleton (0 : Coordinates 1) (by simpa using hopen)

end MathlibExt.SeveralComplexVariables

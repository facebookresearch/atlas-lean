/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.MDP.BellmanEluderDimension

/-!
# Tests for the Bellman eluder dimension

The examples hold for every class of real functions on a measurable space and every family of
measures on it:

* one distribution of the family under which some function of the class has mean larger than the
  tolerance gives a distributional eluder dimension at least $1$; this example assumes a
  nonnegative tolerance and that distribution in the family;
* if every function of the class has mean zero under every distribution of the family, the
  distributional eluder dimension is $0$; this example assumes a nonnegative tolerance and those
  means;
* the Bellman eluder dimension grows with the class of value functions; this example assumes one
  class inside the other.
-/

namespace Cslib.Algorithms.Lean.MarkovDecision.BellmanEluderDimensionTest

open MeasureTheory Cslib.Algorithms.Lean.MarkovDecision ContextualDecisionProcess

variable {Z : Type} [MeasurableSpace Z]

/-- A distribution of the family under which a function of the class has mean larger than the
tolerance gives a distributional eluder dimension at least $1$. The example assumes a nonnegative
tolerance and that distribution in the family. -/
example (𝒢 : Set (Z → ℝ)) (𝒟 : Set (Measure Z)) {ε : ℝ} (hε : 0 ≤ ε) {ν : Measure Z}
    (hν : ν ∈ 𝒟) {g : Z → ℝ} (hg : g ∈ 𝒢) (hmean : ε < |∫ z, g z ∂ν|) :
    1 ≤ distEluderDimension 𝒢 𝒟 ε := by
  refine le_sSup ⟨[ν], ⟨?_, ε, le_rfl, fun i ↦ ?_⟩, by simp⟩
  · intro ρ hρ
    rw [List.mem_singleton.1 hρ]
    exact hν
  · have hi : i.val = 0 := by
      have := i.isLt
      simp only [List.length_singleton] at this
      omega
    refine ⟨g, hg, ?_, ?_⟩
    · simp [hε]
    · simpa [List.get_eq_getElem, hi] using hmean

/-- If every function of the class has mean zero under every distribution of the family, the
distributional eluder dimension is $0$. The example assumes a nonnegative tolerance and those
means. -/
example (𝒢 : Set (Z → ℝ)) (𝒟 : Set (Measure Z)) {ε : ℝ} (hε : 0 ≤ ε)
    (hzero : ∀ g ∈ 𝒢, ∀ ρ ∈ 𝒟, ∫ z, g z ∂ρ = 0) : distEluderDimension 𝒢 𝒟 ε = 0 := by
  refine le_antisymm (sSup_le ?_) zero_le
  rintro n ⟨ρs, ⟨hmem, ε', hε', hind⟩, rfl⟩
  rcases ρs with _ | ⟨ρ, rest⟩
  · simp
  · obtain ⟨g, hg, -, hlt⟩ := hind ⟨0, by simp⟩
    rw [List.get_eq_getElem] at hlt
    simp only [List.getElem_cons_zero, hzero g hg ρ (hmem ρ (by simp)), abs_zero] at hlt
    linarith

/-- The Bellman eluder dimension grows with the class of value functions. The example assumes one
class inside the other. -/
example {X A : Type} {H : ℕ} {level : X → Fin (H + 1)} [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace A] (M : ContextualDecisionProcess X A level)
    {𝓕 𝓕' : Set (X → A → ℝ)} (hF : 𝓕 ⊆ 𝓕') (𝒟 : ℕ → Set (Measure (X × A))) (ε : ℝ) :
    M.bellmanEluderDimension 𝓕 𝒟 ε ≤ M.bellmanEluderDimension 𝓕' 𝒟 ε := by
  refine iSup_mono fun h ↦ distEluderDimension_mono (fun g hg ↦ ?_) (subset_refl _) ε
  obtain ⟨f, hf, rfl⟩ := hg
  exact ⟨f, hF hf, rfl⟩

end Cslib.Algorithms.Lean.MarkovDecision.BellmanEluderDimensionTest

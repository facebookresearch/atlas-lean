/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Sequences.UniversalSubsequences
import Mathlib.NumberTheory.Real.Irrational

/-! # Universal subsequences in a discrete space and on the real line -/

open Set Filter Topology TopologicalSpace

namespace UniversalSubsequencesTest

private def alt (n : ℕ) : Bool := decide (Even n)

private lemma dense_alt (N : ℕ) : Dense (alt '' Ici N) := by
  suffices h : alt '' Ici N = univ by rw [h]; exact dense_univ
  apply eq_univ_of_forall
  rintro (_ | _)
  · exact ⟨2 * N + 1, show N ≤ 2 * N + 1 by omega, by simp [alt]⟩
  · exact ⟨2 * N, show N ≤ 2 * N by omega, by simp [alt]⟩

private lemma alt_limits (a : Bool) : ∃ i : ℕ → ℕ, StrictMono i ∧ Tendsto (alt ∘ i) atTop (𝓝 a) :=
  (dense_tails_iff_all_subsequential_limits alt).mp dense_alt a

example : ∃ i : ℕ → ℕ, StrictMono i ∧ Tendsto (alt ∘ i) atTop (𝓝 false) := alt_limits false
example : Dense (alt '' Ici 10) := (dense_tails_iff_all_subsequential_limits alt).mpr alt_limits 10

example : SeparableSpace Bool := separableSpace_iff_exists_universal_subsequences.mpr ⟨alt, alt_limits⟩

example : ∃ u : ℕ → Bool, (∃ i : ℕ → ℕ, StrictMono i ∧ Tendsto (u ∘ i) atTop (𝓝 true)) ∧
    ∃ j : ℕ → ℕ, StrictMono j ∧ Tendsto (u ∘ j) atTop (𝓝 false) := by
  obtain ⟨u, h⟩ := (separableSpace_iff_exists_universal_subsequences (X := Bool)).mp inferInstance
  exact ⟨u, h true, h false⟩

-- A single visit to false makes the range surjective, but the first tail misses false.
private def once (n : ℕ) : Bool := decide (n ≠ 0)

example : Function.Surjective once ∧ ¬ ∀ a : Bool,
    ∃ i : ℕ → ℕ, StrictMono i ∧ Tendsto (once ∘ i) atTop (𝓝 a) := by
  constructor
  · rintro (_ | _)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  · intro h
    have hm := (dense_tails_iff_all_subsequential_limits once).mpr h 1 false
    have hs : once '' Ici 1 ⊆ {true} := by
      rintro _ ⟨k, hk, rfl⟩
      have hk' : k ≠ 0 := Nat.ne_zero_of_lt hk
      simp [once, hk']
    have hh := closure_mono hs hm
    simp only [isClosed_singleton.closure_eq, mem_singleton_iff, Bool.false_eq_true] at hh

-- An irrational limit is approached by distinct rational values but is never a term.
example : ∃ q : ℕ → ℚ, Function.Injective q ∧ (∀ k, (q k : ℝ) ≠ √2) ∧
    ∃ i : ℕ → ℕ, StrictMono i ∧ Tendsto (fun k ↦ (q (i k) : ℝ)) atTop (𝓝 (√2)) := by
  obtain ⟨q, hq, h⟩ := exists_rat_enumeration_universal_subsequences
  exact ⟨q, hq.1, fun k hk ↦ irrational_sqrt_two ⟨q k, hk⟩, h _⟩

end UniversalSubsequencesTest

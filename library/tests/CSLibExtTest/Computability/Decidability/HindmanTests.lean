/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Decidability.Hindman

/-!
# Clients of the arithmetical Hindman obstruction

These tests use the public theorem and Mathlib's finite sums. The set of all naturals is
an eligible input containing zero. A repeated-value stream shows why the enumeration in the
theorem must use distinct elements.
-/

namespace CSLibExtTest.Computability.Decidability.Hindman

open Cslib.Decidability

private theorem coloring_disagrees_with_first_term :
    ∃ c : ℕ → Fin 2 × Fin 2 × Fin 2, Computable c ∧
      ∀ A : Set ℕ, A.Infinite → IsPi 3 (· ∈ A) →
        ∃ n, Hindman.FS (Nat.nth (· ∈ A)) n ∧ c n ≠ c (Nat.nth (· ∈ A) 0) := by
  obtain ⟨c, hc, hkill⟩ := exists_computable_coloring_no_pi_three_hindman_solution
  refine ⟨c, hc, fun A hAi hA => ?_⟩
  by_contra! h
  exact hkill A hAi hA ⟨c (Nat.nth (· ∈ A) 0), h⟩

private theorem coloring_disagrees_with_zero :
    ∃ c : ℕ → Fin 2 × Fin 2 × Fin 2, Computable c ∧
      ∃ n, n ≠ 0 ∧ c n ≠ c 0 := by
  have hzero : IsPi 0 (· ∈ (Set.univ : Set ℕ)) :=
    ComputablePred.computable_iff.mpr ⟨fun _ => true, Computable.const true, by simp⟩
  obtain ⟨c, hc, hkill⟩ := coloring_disagrees_with_first_term
  have hPi := pi_mono (pi_mono (pi_mono hzero))
  obtain ⟨n, _, hn⟩ := hkill Set.univ Set.infinite_univ hPi
  have hfirst : Nat.nth (· ∈ (Set.univ : Set ℕ)) 0 = 0 := Nat.nth_true 0
  rw [hfirst] at hn
  exact ⟨c, hc, n, fun he => hn (congrArg c he), hn⟩

private theorem enumeration_has_zero_sum :
    Hindman.FS (Nat.nth (· ∈ (Set.univ : Set ℕ))) 0 := by
  have hfirst : Nat.nth (· ∈ (Set.univ : Set ℕ)) 0 = 0 := Nat.nth_true 0
  exact hfirst ▸ Hindman.FS.singleton (Nat.nth (· ∈ (Set.univ : Set ℕ))) 0

private theorem repeated_stream_value_can_contribute_twice :
    Hindman.FS (Stream'.const (1 : ℕ)) 2 ∧
      ¬ ∃ F : Finset ℕ, F.Nonempty ∧ (↑F : Set ℕ) ⊆ {1} ∧ ∑ x ∈ F, x = 2 := by
  refine ⟨Hindman.FS.add_two (Stream'.const 1) 0 1 (by decide), ?_⟩
  rintro ⟨F, hF, hsub, hsum⟩
  have hF' : F = {1} :=
    Finset.eq_singleton_iff_nonempty_unique_mem.mpr ⟨hF, fun _ hx => hsub hx⟩
  simp [hF'] at hsum

end CSLibExtTest.Computability.Decidability.Hindman

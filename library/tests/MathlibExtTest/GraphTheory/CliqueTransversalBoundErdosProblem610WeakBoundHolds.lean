/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.CliqueTransversalBoundErdosProblem610WeakBoundHolds

/-!
# Tests for the clique transversal bound of Erdős Problem 610

For every `C`, the bound supplies clique transversals missing at least `C √n` vertices in all graphs
on sufficiently many vertices `n`. The clique transversal number is computed for edgeless graphs
and for complete graphs with at least two vertices.
-/

namespace MathlibExtTest.GraphTheory.CliqueTransversalBoundErdosProblem610WeakBoundHolds

open MathlibExt.GraphTheory.CliqueTransversalBoundErdosProblem610Wanted

/-- The clique transversal number is attained. -/
private theorem exists_card_eq {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∃ T : Finset (Fin n), T.card = cliqueTransversalNumber G ∧ IsCliqueTransversal G T :=
  Nat.sInf_mem (s := {k | ∃ T : Finset (Fin n), T.card = k ∧ IsCliqueTransversal G T})
    ⟨_, Finset.univ, rfl, fun _ _ hs => by simpa using hs.nonempty⟩

example (C : ℝ) : ∀ᶠ n : ℕ in Filter.atTop, ∀ G : SimpleGraph (Fin n),
    ∃ T : Finset (Fin n), IsCliqueTransversal G T ∧ C * √n ≤ n - T.card := by
  obtain ⟨ω, hω, h⟩ := cliqueTransversalWeakBound_holds
  filter_upwards [hω.eventually_ge_atTop C] with n hn G
  obtain ⟨T, hT, hG⟩ := exists_card_eq G
  refine ⟨T, hG, ?_⟩
  rw [hT]
  linarith [h n G, mul_le_mul_of_nonneg_right hn (Real.sqrt_nonneg n)]

/-- An edgeless graph has no clique with two vertices, so the empty set is a clique transversal. -/
example (n : ℕ) : cliqueTransversalNumber (⊥ : SimpleGraph (Fin n)) = 0 := by
  refine Nat.eq_zero_of_le_zero (Nat.sInf_le ⟨∅, rfl, fun s hs hnt => ?_⟩)
  obtain ⟨x, hx, y, hy, hxy⟩ := hnt
  exact (hs.1 hx hy hxy).elim

/-- The only maximal clique of a complete graph is the whole vertex set. -/
example (n : ℕ) : cliqueTransversalNumber (⊤ : SimpleGraph (Fin (n + 2))) = 1 := by
  have hmax : Maximal (⊤ : SimpleGraph (Fin (n + 2))).IsClique Set.univ :=
    ⟨fun _ _ _ _ h => h, fun _ _ _ => Set.subset_univ _⟩
  refine le_antisymm (Nat.sInf_le ⟨{0}, rfl, fun s hs _ => ?_⟩) ?_
  · have h : Set.univ ⊆ s := hs.2 hmax.1 (Set.subset_univ s)
    exact ⟨0, h (Set.mem_univ 0), by simp⟩
  · obtain ⟨T, hT, hG⟩ := exists_card_eq (⊤ : SimpleGraph (Fin (n + 2)))
    obtain ⟨x, -, hx⟩ := hG _ hmax Set.nontrivial_univ
    rw [← hT]
    exact Finset.card_pos.2 ⟨x, hx⟩

end MathlibExtTest.GraphTheory.CliqueTransversalBoundErdosProblem610WeakBoundHolds

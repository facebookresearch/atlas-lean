/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.RegularGraphsConnectedLinks

/-! # Consequences of regularity and connected links -/

namespace MathlibExtTest.GraphTheory.RegularGraphsConnectedLinks

open MathlibExt.GraphTheory.RegularGraphsConnectedLinksWanted

example : ∃ a : ℕ, ∀ N : ℕ, ∃ n ≥ N, ∃ G : SimpleGraph (Fin n),
    ∀ v, (G.neighborSet v).ncard = a ∧ (G.induce (G.neighborSet v)).Connected := by
  obtain ⟨a, b, c, d, e, h⟩ := conjecture_holds
  refine ⟨a, fun N ↦ ?_⟩
  obtain ⟨n, hn, G, hr, hc⟩ := h N
  refine ⟨n, hn, G, fun v ↦ ⟨?_, ?_⟩⟩
  · simpa using (hr v (Set.mem_univ v)).1
  · have h := hc {v} (by simp) (by simp)
    have he : link G {v} = G.neighborSet v := by
      ext w
      change (∀ s ∈ ({v} : Finset (Fin n)), G.Adj s w) ↔ G.Adj v w
      simp
    rw [← he]
    exact h

example (N : ℕ) : ∃ n ≥ N, ∃ G : SimpleGraph (Fin n), ∃ S : Finset (Fin n),
    S.card = 6 ∧ G.IsClique (S : Set (Fin n)) := by
  obtain ⟨_, _, _, _, _, h⟩ := conjecture_holds
  obtain ⟨n, hn, G, _, hc⟩ := h N
  refine ⟨n, hn, G, ?_⟩
  have extend (k : ℕ) (hk : k ≤ 6) :
      ∃ S : Finset (Fin n), S.card = k ∧ G.IsClique (S : Set (Fin n)) := by
    induction k with
    | zero => exact ⟨∅, rfl, by simp⟩
    | succ k ih =>
      obtain ⟨S, hS, hcl⟩ := ih (by omega)
      obtain ⟨x, hx⟩ := (hc S (by omega) hcl).nonempty.some
      have hnot : x ∉ S := fun hmem ↦ G.loopless.irrefl x (hx x hmem)
      refine ⟨insert x S, by rw [Finset.card_insert_of_notMem hnot, hS], ?_⟩
      intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_insert] at ha hb
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · exact (hab rfl).elim
      · exact (hx _ hb).symm
      · exact hx _ ha
      · exact hcl ha hb hab
  exact extend 6 le_rfl

end MathlibExtTest.GraphTheory.RegularGraphsConnectedLinks

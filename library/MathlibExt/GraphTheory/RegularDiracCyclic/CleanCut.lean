/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.RegularDiracCyclic.CutMoves

/-!
# Cleaning a sparse cut

Penalizing the imbalance in a minimum cut forces a lower bound on the internal degree on both
sides without losing control of the cut size.
-/

namespace SimpleGraph

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Splitting a vertex's neighbours across a cut recovers its degree. -/
public theorem neighbor_card_split (v : V) (A : Finset V) :
    (G.neighborFinset v ∩ A).card + (G.neighborFinset v ∩ Aᶜ).card = G.degree v := by
  have he : G.neighborFinset v ∩ Aᶜ = G.neighborFinset v \ A := by ext z; simp
  rw [he, card_inter_add_card_sdiff, G.card_neighborFinset_eq_degree]

private theorem neighbors_erase_self (A : Finset V) (v : V) :
    G.neighborFinset v ∩ A.erase v = G.neighborFinset v ∩ A := by
  ext z
  by_cases hv : z = v <;> simp [hv]

/-- A balanced cut can be modified without increasing its edge count until every vertex has
at least half its degree, less `n/10`, on its own side. The larger side's excess over `n`
costs at most five times the original cut edge count divided by `n`. -/
public theorem exists_clean_sparse_cut {n : ℕ} (hm : Fintype.card V = 2 * n)
    (A : Finset V) (ha : A.card = n) :
    ∃ Q : Finset V, n ≤ Q.card ∧ n * (Q.card - n) ≤ 5 * (G.interedges A Aᶜ).card ∧
      (G.interedges Q Qᶜ).card ≤ (G.interedges A Aᶜ).card ∧
      (∀ v ∈ Q, 5 * G.degree v ≤ 10 * (G.neighborFinset v ∩ Q).card + n) ∧
      (∀ v ∈ Qᶜ, 5 * G.degree v ≤ 10 * (G.neighborFinset v ∩ Qᶜ).card + n) := by
  let imb (Q : Finset V) := Q.card - n + (n - Q.card)
  let score (Q : Finset V) := 5 * (G.interedges Q Qᶜ).card + n * imb Q
  have symm (Q : Finset V) : score Qᶜ = score Q := by
    have h := card_add_card_compl Q
    have hi : imb Qᶜ = imb Q := by dsimp [imb]; omega
    have hsym := G.symm
    simp only [score, compl_compl, hi]
    rw [show (G.interedges Qᶜ Q).card = (G.interedges Q Qᶜ).card from Rel.card_interedges_comm ..]
  obtain ⟨D, _, hbest⟩ := exists_min_image (univ : Finset (Finset V)) score univ_nonempty
  obtain ⟨Q, hQ, best⟩ : ∃ Q, n ≤ Q.card ∧ ∀ T, score Q ≤ score T := by
    by_cases hl : n ≤ D.card
    · exact ⟨D, hl, fun T ↦ hbest T (mem_univ T)⟩
    · have h := card_add_card_compl D
      exact ⟨Dᶜ, by omega, fun T ↦ symm D ▸ hbest T (mem_univ T)⟩
  have local_deg (T : Finset V) (opt : ∀ X, score T ≤ score X) (v : V) (hv : v ∈ T) :
      5 * G.degree v ≤ 10 * (G.neighborFinset v ∩ T).card + n := by
    have hm := opt (T.erase v)
    have hpen : imb (T.erase v) ≤ imb T + 1 := by
      dsimp [imb]
      rw [card_erase_of_mem hv]
      omega
    have hm' := Nat.mul_le_mul_left n hpen
    dsimp only [score] at hm
    rw [compl_erase] at hm
    rw [show n * (imb T + 1) = n * imb T + n by ring] at hm'
    have he := G.card_crossing_move (Finset.notMem_erase v T)
    have hni : G.neighborFinset v ∩ insert v Tᶜ = G.neighborFinset v ∩ Tᶜ := by
      ext z
      by_cases hz : z = v <;> simp [hz]
    rw [insert_erase hv, neighbors_erase_self, compl_erase, hni] at he
    have hd := G.neighbor_card_split v T
    omega
  have hc := best A
  have hi : imb A = 0 := by simp [imb, ha]
  have hiQ : imb Q = Q.card - n := by dsimp [imb]; omega
  simp only [score, hi, hiQ, mul_zero, add_zero] at hc
  exact ⟨Q, hQ, by omega, by omega, local_deg Q best,
    local_deg Qᶜ (fun X ↦ symm Q ▸ best X)⟩

end SimpleGraph

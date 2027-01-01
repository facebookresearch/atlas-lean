/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.RegularDiracCyclic.DenseCorePaths
import MathlibExt.GraphTheory.RegularDiracCyclic.CutMoves
public import Mathlib.Combinatorics.SimpleGraph.Density
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Hamilton-connected graphs with few nonedges

Summing degree deficits bounds the number of vertices outside the dense core. This gives a
Hamilton path between prescribed endpoints.
-/

open Finset
namespace SimpleGraph

/-- If at most `L|V|/2` ordered pairs are nonedges (counting the diagonal), `2L+1 ≤ |V|`,
and the minimum degree is at least `L+2`, any two distinct vertices are the endpoints of a
Hamilton path. -/
public theorem exists_hamiltonian_path_of_few_nonedges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {L : ℕ} (hL : 2 * L + 1 ≤ Fintype.card V)
    (hmin : ∀ v, L + 2 ≤ G.degree v)
    (hmiss : 2 * (Fintype.card V * Fintype.card V - (G.interedges univ univ).card) ≤
      L * Fintype.card V)
    {a b : V} (hab : a ≠ b) : ∃ p : G.Walk a b, p.IsHamiltonian := by
  let m := Fintype.card V
  let K := univ.filter fun v ↦ m + 1 ≤ 2 * G.degree v
  have hsum : ∑ v, (m - G.degree v) = m * m - (G.interedges univ univ).card := by
    have he := G.card_interedges_eq_sum_card_neighbors univ univ
    simp only [inter_univ, card_neighborFinset_eq_degree] at he
    have hz : (∑ v, (m - G.degree v)) + (∑ v, G.degree v) = m * m := by
      rw [← sum_add_distrib]
      simp only [Nat.sub_add_cancel (G.degree_lt_card_verts _).le, sum_const, card_univ,
        nsmul_eq_mul, Nat.cast_id, m]
    omega
  have hsmall : Kᶜ.card ≤ L := by
    refine Nat.le_of_mul_le_mul_right (c := m) ?_ (by dsimp [m]; omega)
    calc
      _ = ∑ _ ∈ Kᶜ, m := by simp
      _ ≤ ∑ v ∈ Kᶜ, 2 * (m - G.degree v) := by
        apply sum_le_sum
        intro v hv
        have hlow : ¬m + 1 ≤ 2 * G.degree v := by simpa [K] using hv
        omega
      _ ≤ ∑ v, 2 * (m - G.degree v) := sum_le_sum_of_subset (subset_univ _)
      _ = _ := by rw [← mul_sum, hsum]
      _ ≤ _ := hmiss
  have hs := card_add_card_compl K
  apply G.exists_hamiltonian_path_of_dense_core K (by omega) (fun v hv ↦ (mem_filter.mp hv).2)
    (fun v ↦ (by omega : Kᶜ.card + 2 ≤ L + 2).trans (hmin v)) hab

end SimpleGraph

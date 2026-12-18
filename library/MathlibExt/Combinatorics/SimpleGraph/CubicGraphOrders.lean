/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! # Cubic graphs on a prescribed number of vertices -/

@[expose] public section

namespace SimpleGraph

/-- **Even cycle with an antipodal matching.**
For each natural $k$, use the labels from zero through $2k+3$, with consecutive labels adjacent
cyclically. Join two labels also when their ordinary absolute difference is $k+2$. Thus each
chord spans half of the cycle of length $2k+4$; adjacency is decidable.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, Theorem 1.3.5, p. 10: the authors construct a cubic graph at every even order
at least four by adding opposite pairs to a cycle. Here the order is parameterized by $2k+4$. -/
def antipodalCycle (k : ℕ) : SimpleGraph (Fin (2 * k + 4)) :=
  cycleGraph _ ⊔ fromRel (fun u v => v.val = u.val + (k + 2))

instance (k : ℕ) : DecidableRel (antipodalCycle k).Adj := fun _ _ =>
  inferInstanceAs (Decidable ((_ ∨ (_ ∧ (_ ∨ _))) : Prop))

private def half (k : ℕ) : Fin (2 * k + 4) := ⟨k + 2, by omega⟩

private theorem chord_iff (k : ℕ) (u v : Fin (2 * k + 4)) :
    (fromRel fun a b : Fin (2 * k + 4) => b.val = a.val + (k + 2)).Adj u v ↔
      v = u + half k := by
  rw [fromRel_adj, Fin.ext_iff, Fin.val_add_eq_ite]
  simp only [half, ne_eq, Fin.ext_iff]
  by_cases h : 2 * k + 4 ≤ u.val + (k + 2) <;> simp only [h, ↓reduceIte] <;> omega

/-- **The three neighbors of each vertex in the antipodal cycle.**
Let $n=2k+4$ for a natural $k$. In the cycle with opposite pairs joined, the neighbors of any
label $u$ are exactly $u-1$, $u+1$, and $u+(k+2)$, with all label arithmetic modulo $n$.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, Theorem 1.3.5, p. 10: the construction at even orders at least four is cubic.
Here its entire finite neighbor set is identified in modular notation. -/
theorem antipodalCycle_neighborFinset (k : ℕ) (u : Fin (2 * k + 4)) :
    (antipodalCycle k).neighborFinset u = {u + ⟨k + 2, by omega⟩, u - 1, u + 1} := by
  ext v
  rw [mem_neighborFinset, antipodalCycle, sup_adj, chord_iff, ← mem_neighborFinset,
    cycleGraph_neighborFinset]
  simp only [Finset.mem_insert, Finset.mem_singleton, half]
  tauto

private theorem half_ne_one (k : ℕ) : half k ≠ 1 := by
  intro h
  have he := congrArg Fin.val h
  change k + 2 = 1 at he
  omega

private theorem half_ne_neg_one (k : ℕ) : half k ≠ -1 := by
  intro h
  have he := congrArg Fin.val (show half k + 1 = 0 by simp [h])
  rw [Fin.val_add_eq_ite] at he
  change (if 2 * k + 4 ≤ k + 2 + 1 then _ else k + 2 + 1) = 0 at he
  split at he <;> omega

/-- **The cycle with opposite pairs joined is cubic.**
For every natural $k$, each vertex of the simple graph on $2k+4$ labels with cycle edges and
antipodal chords has degree three. The predecessor, successor and opposite vertex are distinct.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, Theorem 1.3.5, p. 10, for even orders at least four. Here regularity is a
property of the explicit indexed graph, with $k=0$ giving four vertices. -/
theorem antipodalCycle_cubic (k : ℕ) : (antipodalCycle k).IsRegularOfDegree 3 := by
  intro u
  rw [← card_neighborFinset_eq_degree, antipodalCycle_neighborFinset]
  have ha : u + half k ∉ ({u - 1, u + 1} : Finset _) := by
    simp [sub_eq_add_neg, half_ne_one, half_ne_neg_one]
  change ({u + half k, u - 1, u + 1} : Finset _).card = 3
  rw [Finset.card_insert_of_notMem ha, ← cycleGraph_degree_two_le, cycleGraph_degree_three_le]

/-- **Edge count of the even cycle with antipodal chords.**
The finite simple graph on $2k+4$ cyclically ordered labels, with each opposite pair joined in
addition to the cycle edges, has exactly $3(k+2)$ unordered edges for every natural $k$.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, Theorem 1.3.5, p. 10, constructs a cubic graph at even orders at least four;
Theorem 1.3.14, pp. 15–16, uses the degree sum to exclude odd orders at least five. This is the
edge count specialized to the indexed construction. -/
theorem antipodalCycle_card_edgeFinset (k : ℕ) :
    (antipodalCycle k).edgeFinset.card = 3 * (k + 2) := by
  have h := (antipodalCycle k).sum_degrees_eq_twice_card_edges
  simp only [(antipodalCycle_cubic k).degree_eq, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul] at h
  omega

/-- **The antipodal cycle has a Hamiltonian cycle.**
On $2k+4$ labelled vertices, for every natural $k$, the graph consisting of the cycle edges
and the opposite pairs admits a cycle visiting each vertex just once before returning.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, Theorem 1.3.5, p. 10, constructs a cubic graph for even orders at least four.
Hamiltonicity is proved here as an additional property of that construction. -/
theorem antipodalCycle_isHamiltonian (k : ℕ) : (antipodalCycle k).IsHamiltonian :=
  IsHamiltonian.mono (G := cycleGraph (2 * k + 4)) le_sup_left (isHamiltonian_cycleGraph (by omega))

/-- **Possible orders of finite simple cubic graphs.**
A simple graph on $n$ labelled vertices with decidable adjacency and degree three at every vertex
exists precisely when $n$ is zero or $n$ is even and at least four. At zero the universal degree
condition is vacuous; orders one, two and three are excluded.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, Theorem 1.3.5, p. 10 (construction for even $n\ge4$), and Theorem 1.3.14,
pp. 15–16 (nonexistence for odd $n\ge5$). The full equivalence, including smaller orders and
the vacuous
zero-vertex case, is proved here. -/
theorem exists_cubic_iff (n : ℕ) :
    (∃ G : SimpleGraph (Fin n), ∃ _ : DecidableRel G.Adj, G.IsRegularOfDegree 3) ↔
      n = 0 ∨ 4 ≤ n ∧ Even n := by
  constructor
  · rintro ⟨G, hd, hG⟩
    by_cases hz : n = 0
    · exact Or.inl hz
    · let v : Fin n := ⟨0, by omega⟩
      have hv := G.degree_lt_card_verts v
      have he := G.sum_degrees_eq_twice_card_edges
      simp only [hG.degree_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul] at he
      rw [hG.degree_eq, Fintype.card_fin] at hv
      exact Or.inr ⟨by omega, Nat.even_iff.mpr (by omega)⟩
  · rintro (rfl | ⟨hn, j, hj⟩)
    · exact ⟨⊥, inferInstance, fun v => Fin.elim0 v⟩
    · obtain ⟨k, hk⟩ : ∃ k, n = 2 * k + 4 := ⟨j - 2, by omega⟩
      rw [hk]
      exact ⟨antipodalCycle k, inferInstance, antipodalCycle_cubic k⟩

end SimpleGraph

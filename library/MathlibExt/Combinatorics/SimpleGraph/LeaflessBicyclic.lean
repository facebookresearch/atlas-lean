/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Branch degrees in a leafless bicyclic graph

A finite connected simple graph is bicyclic when it has one more edge than vertices.
Suppose that no vertex has degree one. The sum of the degrees in excess of two is
$\sum_v (\deg(v)-2)=2$. Either one vertex has degree four or two distinct vertices
have degree three. Every other vertex has degree two.

Smirnov counts the branch vertices separately for graphs of maximum degree at most
three and graphs of larger maximum degree. The classification here combines those
counts across all orders, independently of the index maximization problem.

## References

* [N. Smirnov, *Bicyclic Graphs with Maximum Complementary Diminished Sombor Index*
  (§1, p. 100, §3.1, proof of Lemma 3.1, the display preceding (8), (8) and case (i),
  p. 102, §3.2, Lemma 3.2, row $L=0$ and (14), p. 103, and §4, order four and the
  proofs of Lemmas 4.1 and 4.2, p. 105)][smirnov2026bicyclic].
-/

open Finset

namespace SimpleGraph

/-- In a finite connected simple graph with one more edge than vertices and no vertex of
degree one, the degree excess over two sums to two. Exactly one vertex has degree four
or exactly two have degree three, with degree two everywhere else. Connectivity and the
edge count rule out isolated vertices, so natural subtraction loses no negative terms.

Source: [N. Smirnov, *Bicyclic Graphs with Maximum Complementary Diminished Sombor Index*
(§1, p. 100, §3.1, proof of Lemma 3.1, the display before (8), (8) and (i), p. 102,
§3.2, Lemma 3.2, row $L=0$ and (14), p. 103, and §4, order four and proofs of Lemmas
4.1 and 4.2, p. 105)][smirnov2026bicyclic]. The uniform statement combines those
counts for both maximum-degree ranges and all orders. -/
public lemma branch_degrees_of_leafless_bicyclic {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected)
    (hE : G.edgeFinset.card = Fintype.card V + 1) (hL : ∀ v, G.degree v ≠ 1) :
    (∑ v, (G.degree v - 2)) = 2 ∧
      ((∃ x, G.degree x = 4 ∧ ∀ v, v ≠ x → G.degree v = 2) ∨
        (∃ x y, x ≠ y ∧ G.degree x = 3 ∧ G.degree y = 3 ∧
          ∀ v, v ≠ x → v ≠ y → G.degree v = 2)) := by
  classical
  have hdeg := G.sum_degrees_eq_twice_card_edges
  rw [hE] at hdeg
  obtain ⟨u, _, hu⟩ := exists_ne_zero_of_sum_ne_zero (show (∑ v, G.degree v) ≠ 0 by omega)
  have : Nontrivial V := nontrivial_of_degree_ne_zero hu
  have hmin (v : V) : 2 ≤ G.degree v := by
    have hpos := hG.preconnected.degree_pos_of_nontrivial v
    have hne := hL v
    omega
  let e (v : V) := G.degree v - 2
  have hsum : (∑ v, e v) = 2 := by
    have h : (∑ v, e v) + (∑ _ : V, (2 : ℕ)) = ∑ v, G.degree v := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun v _ => Nat.sub_add_cancel (hmin v)
    rw [sum_const, card_univ, Nat.nsmul_eq_mul, hdeg] at h
    omega
  have rest {s : Finset V} (hz : (∑ v ∈ s, e v) = 0) {v : V} (hv : v ∈ s) :
      G.degree v = 2 := by
    have h := add_sum_erase s e hv
    rw [hz] at h
    have hzero : e v = 0 := by omega
    change G.degree v - 2 = 0 at hzero
    have hlow := hmin v
    omega
  refine ⟨hsum, ?_⟩
  obtain ⟨x, hx, hxpos⟩ := exists_ne_zero_of_sum_ne_zero (show (∑ v, e v) ≠ 0 by omega)
  have hxsum := add_sum_erase univ e hx
  rw [hsum] at hxsum
  by_cases hz : (∑ v ∈ univ.erase x, e v) = 0
  · have hex : e x = 2 := by omega
    change G.degree x - 2 = 2 at hex
    exact Or.inl ⟨x, by omega, fun v hv => rest hz (mem_erase.mpr ⟨hv, mem_univ v⟩)⟩
  obtain ⟨y, hy, hypos⟩ := exists_ne_zero_of_sum_ne_zero hz
  have hysum := add_sum_erase (univ.erase x) e hy
  have hex : e x = 1 := by omega
  have hey : e y = 1 := by omega
  have hz' : (∑ v ∈ (univ.erase x).erase y, e v) = 0 := by omega
  change G.degree x - 2 = 1 at hex
  change G.degree y - 2 = 1 at hey
  exact Or.inr ⟨x, y, (mem_erase.mp hy).1.symm, by omega, by omega,
    fun v hv hw => rest hz' (mem_erase.mpr ⟨hw, mem_erase.mpr ⟨hv, mem_univ v⟩⟩)⟩

end SimpleGraph

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Large independent sets of low-degree vertices in trees

A finite tree on `n ≥ 2` vertices has an independent set `I` of vertices of degree at most `2`
with `n ≤ 4 * #I`.

Since a tree has `n - 1` edges, its degree sum is `2n - 2`; together with minimum degree `1`, this
forces at least `(n + 2) / 2` vertices of degree at most `2`. One colour class of the proper
`2`-colouring of the tree contains at least half of them, and colour classes are independent.

## Main results

* `SimpleGraph.IsTree.exists_isIndepSet_degree_le_two`: the independent set exists.
-/

@[expose] public section

open Finset

namespace SimpleGraph

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A finite tree on at least two vertices has an independent set `I` of vertices of degree at
most `2` whose size is at least a quarter of the number of vertices. -/
theorem IsTree.exists_isIndepSet_degree_le_two (hTree : G.IsTree) (hn : 2 ≤ Fintype.card V) :
    ∃ I : Finset V, G.IsIndepSet (I : Set V) ∧ Fintype.card V ≤ 4 * #I ∧
      ∀ v ∈ I, G.degree v ≤ 2 := by
  classical
  set n := Fintype.card V
  have hc := hTree.coloringTwo
  set S := Finset.univ.filter (fun v : V => G.degree v ≤ 2)
  set S0 := S.filter (fun v => hc v = (0 : Fin 2))
  set S1 := S.filter (fun v => hc v = (1 : Fin 2))
  have hDisj : Disjoint S0 S1 := by
    apply Finset.disjoint_filter.mpr
    intro v _ h0 h1
    simp_all
  have hSpart : S0 ∪ S1 = S := by
    ext v
    simp only [S0, S1, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
    · intro hv
      have : hc v = 0 ∨ hc v = 1 := by
        have hlt := (hc v).isLt
        have hval : (hc v).val = 0 ∨ (hc v).val = 1 := by omega
        rcases hval with h | h <;> [left; right] <;> exact Fin.ext h
      rcases this with h | h
      · left; exact ⟨hv, h⟩
      · right; exact ⟨hv, h⟩
  have hScard : #S0 + #S1 = #S := by
    rw [← Finset.card_union_of_disjoint hDisj, hSpart]
  have hNontrivial : Nontrivial V := by
    rw [← Fintype.one_lt_card_iff_nontrivial]; omega
  have hEdges : #G.edgeFinset + 1 = n := hTree.card_edgeFinset
  have hSumDeg : ∑ v : V, G.degree v = 2 * #G.edgeFinset := G.sum_degrees_eq_twice_card_edges
  have hMinDeg : ∀ v : V, 1 ≤ G.degree v := fun v => by
    have h1 := G.minDegree_le_degree v
    have hmd : G.minDegree = 1 := hTree.minDegree_eq_one_of_nontrivial
    omega
  have hSbig : n + 2 ≤ 2 * #S := by
    set T := Finset.univ.filter (fun v : V => ¬ G.degree v ≤ 2)
    have hPart : #S + #T = n := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter_not _ _ _)]
      congr 1; ext v; simp [or_iff_not_imp_left]
    have hSumSplit : (∑ v ∈ S, G.degree v) + (∑ v ∈ T, G.degree v) = 2 * #G.edgeFinset := by
      rw [← hSumDeg, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v => G.degree v ≤ 2)]
    have hSumS : ∑ v ∈ S, G.degree v ≤ 2 * #S := by
      calc ∑ v ∈ S, G.degree v
          ≤ ∑ _ ∈ S, 2 := Finset.sum_le_sum (fun v hv => by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hv; exact hv)
        _ = 2 * #S := by simp [Finset.sum_const, smul_eq_mul, mul_comm]
    have hSumT : 3 * #T ≤ ∑ v ∈ T, G.degree v := by
      calc 3 * #T = ∑ _ ∈ T, 3 := by simp [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ v ∈ T, G.degree v := Finset.sum_le_sum (fun v hv => by
            simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hv; omega)
    have hSumSLower : #S ≤ ∑ v ∈ S, G.degree v := by
      calc #S = ∑ _ ∈ S, 1 := by simp [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ v ∈ S, G.degree v := Finset.sum_le_sum (fun v _ => hMinDeg v)
    omega
  have hHalf : #S ≤ 2 * #S0 ∨ #S ≤ 2 * #S1 := by omega
  have hIndep (c : Fin 2) : G.IsIndepSet ((S.filter (fun v => hc v = c) : Finset V) : Set V) := by
    intro u hu v hv _ hadj
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hu hv
    exact hc.valid hadj (hu.2.trans hv.2.symm)
  have hDeg (c : Fin 2) : ∀ v ∈ S.filter (fun v => hc v = c), G.degree v ≤ 2 := by
    intro v hv
    simpa [S] using (Finset.mem_filter.mp hv).1
  rcases hHalf with h | h
  · exact ⟨S0, hIndep 0, by omega, hDeg 0⟩
  · exact ⟨S1, hIndep 1, by omega, hDeg 1⟩

end SimpleGraph

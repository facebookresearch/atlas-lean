/-
Copyright (c) 2026 Egor Lyfar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Egor Lyfar
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Positivity

/-!
# The Caro–Wei independence bound

Every finite graph has an independent set of size at least
`∑ v, 1 / (G.degree v + 1)`.

This is a port of the reusable Caro–Wei proof from Vilin97/lean-pool
(`LeanPool/Erdos132ThreeChain/CaroWei.lean`, theorem
`Erdos132ThreeChain.carowei`), revision
`faa8c032722c955187fae103c96e8e93066f4592`, released under Apache 2.0.
The upstream proof is stated for a raw symmetric irreflexive adjacency
relation on a vertex `Finset`; here it is adapted to Mathlib's native
`SimpleGraph`, `degree`, `IsIndepSet`, and `indepNum` APIs.

## Main results

- `SimpleGraph.exists_isIndepSet_caroWei`: existence of an independent set
  attaining the reciprocal degree-sum bound.
- `SimpleGraph.caroWei_le_indepNum`: the bound restated via `G.indepNum`.
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]

/-- Auxiliary Caro–Wei bound over an explicit vertex `Finset`, using global
degrees throughout. -/
private theorem caroWei_aux (t : Finset V) :
    ∃ s ⊆ t, G.IsIndepSet (s : Set V) ∧
      ∑ v ∈ t, (1 : ℝ) / (G.degree v + 1) ≤ s.card := by
  classical
  induction t using Finset.strongInduction with
  | _ t ih =>
    rcases t.eq_empty_or_nonempty with rfl | htne
    · exact ⟨∅, by simp, by simp, by simp⟩
    obtain ⟨v, hv, hmin⟩ := Finset.exists_min_image t (fun v => G.degree v) htne
    -- Recurse outside the closed neighbourhood of a minimum-degree vertex.
    let N := t ∩ insert v (G.neighborFinset v)
    have hNt : N ⊆ t := Finset.inter_subset_left
    have hvN : v ∈ N := Finset.mem_inter.mpr ⟨hv, Finset.mem_insert_self _ _⟩
    obtain ⟨s, hs, hind, hsum⟩ := ih (t \ N) (Finset.sdiff_ssubset hNt ⟨v, hvN⟩)
    simp only [N, Finset.sdiff_inter_self_left, Finset.subset_sdiff, Finset.disjoint_insert_right]
      at hs
    obtain ⟨hst, hvs, hdisj⟩ := hs
    refine ⟨insert v s, Finset.insert_subset hv hst, ?_, ?_⟩
    · rw [Finset.coe_insert]
      refine hind.insert fun u hu _ ↦ ?_
      have hnot : ¬ G.Adj v u := fun h ↦
        Finset.disjoint_left.mp hdisj hu ((G.mem_neighborFinset v u).mpr h)
      exact ⟨hnot, fun h ↦ hnot h.symm⟩
    · rw [Finset.card_insert_of_notMem hvs, Nat.cast_add_one, ← Finset.sum_sdiff hNt]
      refine add_le_add hsum ?_
      -- Each removed term is at most the term for `v`, so together they contribute at most one.
      calc
        _ ≤ N.card • (1 / ((G.degree v : ℝ) + 1)) := by
          refine Finset.sum_le_card_nsmul _ _ _ fun u hu ↦ ?_
          apply one_div_le_one_div_of_le (by positivity)
          exact_mod_cast Nat.add_le_add_right (hmin u (hNt hu)) 1
        _ ≤ 1 := by
          rw [nsmul_eq_mul, mul_one_div, div_le_one (by positivity)]
          have hcard : N.card ≤ G.degree v + 1 := by
            rw [← G.card_neighborFinset_eq_degree v]
            exact (Finset.card_le_card Finset.inter_subset_right).trans (Finset.card_insert_le _ _)
          exact_mod_cast hcard

/-- **Caro–Wei bound.** Every finite graph has an independent set of size at
least the sum over its vertices of the reciprocal of one more than the
degree. -/
theorem exists_isIndepSet_caroWei :
    ∃ s : Finset V, G.IsIndepSet (s : Set V) ∧
      ∑ v, (1 : ℝ) / (G.degree v + 1) ≤ s.card := by
  obtain ⟨s, -, hs, hcard⟩ := G.caroWei_aux Finset.univ
  exact ⟨s, hs, by simpa using hcard⟩

/-- **Caro–Wei bound for the independence number.** For every finite simple graph $G$, the
independence number of $G$ is at least $\sum_{v} \frac{1}{\deg(v) + 1}$, the sum running over all
vertices $v$ of $G$. -/
theorem caroWei_le_indepNum :
    ∑ v, (1 : ℝ) / (G.degree v + 1) ≤ G.indepNum := by
  obtain ⟨s, hs, hsum⟩ := G.exists_isIndepSet_caroWei
  have hle : (s.card : ℝ) ≤ G.indepNum := by exact_mod_cast hs.card_le_indepNum
  exact hsum.trans hle

end SimpleGraph

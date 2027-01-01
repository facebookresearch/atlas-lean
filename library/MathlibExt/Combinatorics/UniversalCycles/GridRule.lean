/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.Packing

/-!
# Decomposition properties that pass from grids to disjoint unions
-/

namespace MathlibExt.Combinatorics.UniversalCycles

/-- **Transversal tiling criterion.** Let $P$ be a property of finite edge families on a
finite alphabet. Fix $k,a$ and a color set. The criterion requires $P$ for the empty
family, closure under edge-disjoint unions, and $P$ for every grid obtained by taking one
vertex of each of $k$ distinct colors of size $a$. Vertices of other colors do not enter
the grid.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: decompositions; grid
packing criterion)][glockJoosKuhnOsthus2020]. -/
@[expose] public def GridPackingRule {V : Type*} [Fintype V] [DecidableEq V] (J : Type*)
    [DecidableEq J] (k a : ℕ) (P : Finset (Finset V) → Prop) : Prop :=
  P ∅ ∧ (∀ H K, Disjoint H K → P H → P K → P (H ∪ K)) ∧ ∀ (c : V → J) (T : Finset J),
    T.card = k → (∀ j ∈ T, (Finset.univ.filter (c · = j)).card = a) →
      P ((Finset.univ.powersetCard k).filter fun e ↦ e.image c = T)

/-- **Double cycles satisfy the transversal tiling criterion.** On any finite alphabet
and any color set, exact partitions into tight cycles of length $2k$ satisfy the criterion
with class size $2k$ for $k>0$.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: tight cycles; grid
specialization)][glockJoosKuhnOsthus2020]. -/
public theorem double_cycle_grid_rule {V : Type*} [Fintype V] [DecidableEq V] (J : Type*)
    [DecidableEq J] (k : ℕ) [NeZero k] :
    GridPackingRule J k (2 * k) (HasCyclePartition (V := V) k) :=
  ⟨⟨∅, by simp, by simp⟩, fun _ _ hd ha hb ↦ cycle_partition_pair ha hb hd,
    fun c T hT hc ↦ partition_color_grid c T hT hc⟩

/- **Closure under finite disjoint unions.** If an edge-family property holds for the
empty family and is closed under binary edge-disjoint unions, it holds for the union of
any finite collection of pairwise disjoint families having the property.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(decompositions)][glockJoosKuhnOsthus2020]. -/
private theorem packing_disjoint_union {V I : Type*} [DecidableEq V] {P : Finset (Finset V) → Prop}
    (empty : P ∅) (join : ∀ H K, Disjoint H K → P H → P K → P (H ∪ K)) (S : Finset I)
    (H : I → Finset (Finset V)) (dj : (S : Set I).PairwiseDisjoint H) (h : ∀ i ∈ S, P (H i)) :
    P (S.biUnion H) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using empty
  | insert i S hi ih =>
    rw [Finset.biUnion_insert]
    apply join
    · apply Finset.disjoint_left.mpr
      intro e he hx
      obtain ⟨j, hj, hje⟩ := Finset.mem_biUnion.mp hx
      exact Finset.disjoint_left.mp (dj (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hj)
        (fun h ↦ hi (h ▸ hj))) he hje
    · exact h _ (Finset.mem_insert_self _ _)
    · exact ih (fun _ hu _ hv neq ↦
        dj (Finset.mem_insert_of_mem hu) (Finset.mem_insert_of_mem hv) neq)
        (fun _ h' ↦ h _ (Finset.mem_insert_of_mem h'))

/-- **Finite disjoint unions under a tiling criterion.** If an edge-family property $P$
satisfies the transversal tiling criterion for $k,a$, any finite disjoint union of families
with $P$ has $P$.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here:
decompositions)][glockJoosKuhnOsthus2020]. -/
public theorem grid_rule_union {V I J : Type*} [Fintype V] [DecidableEq V] [DecidableEq J]
    {k a : ℕ} {P : Finset (Finset V) → Prop} (rule : GridPackingRule J k a P) (S : Finset I)
    (H : I → Finset (Finset V)) (dj : (S : Set I).PairwiseDisjoint H) (h : ∀ i ∈ S, P (H i)) :
    P (S.biUnion H) :=
  packing_disjoint_union rule.1 rule.2.1 S H dj h

end MathlibExt.Combinatorics.UniversalCycles

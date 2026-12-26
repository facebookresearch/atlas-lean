/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`MSS/ForestRealRooted.lean` (godsil-gutman-lean; forest involution argument only):
Copyright (c) 2026 Carles Marín. All rights reserved.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: Carles Marín
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# The matching polynomial of a graph

Let `G` be a simple graph on a finite vertex type with `N` vertices, and let `m i` be the number
of matchings of `G` with `i` edges. The *matching polynomial* of `G` is
`μ_G = ∑_{0 ≤ i ≤ N / 2} (-1) ^ i * m i * X ^ (N - 2 * i)`.

A matching is a subgraph `M : G.Subgraph` with `M.IsMatching`: every vertex of `M` has exactly one
neighbor in `M`. Such a subgraph is determined by its edge set
(`SimpleGraph.Subgraph.IsMatching.injOn_edgeSet`), so `m i` is
`Nat.card {M : G.Subgraph // M.IsMatching ∧ M.edgeSet.ncard = i}`.

## Main definitions and results

* `SimpleGraph.matchingPolynomial`: the matching polynomial `μ_G`, with integer coefficients.
* `SimpleGraph.card_isMatching_ncard_edgeSet_zero`: `m 0 = 1`.
* `SimpleGraph.card_isMatching_ncard_edgeSet_one`: `m 1` is the number of edges.
* `SimpleGraph.card_isMatching_ncard_edgeSet_eq_zero_of_lt`: `m i = 0` when `N < 2 * i`, so
  the sum may run over any `range n` with `N / 2 < n`
  (`SimpleGraph.matchingPolynomial_eq_sum_range`).
* `SimpleGraph.coeff_matchingPolynomial`: for `2 * i ≤ N`, the coefficient of `X ^ (N - 2 * i)`
  is `(-1) ^ i * m i`.
* `SimpleGraph.matchingPolynomial_monic`, `SimpleGraph.natDegree_matchingPolynomial`: `μ_G` is
  monic of degree `N`.
* `SimpleGraph.matchingPolynomial_eq_sum_isMatching`: the same polynomial as a sum over individual
  matching subgraphs.
* `SimpleGraph.IsAcyclic.matchingPolynomial_eq_charpoly`: for a forest, `μ_G` is the
  characteristic polynomial of the adjacency matrix.

## Proof of the forest identity

Expanding `det (X • 1 - A)` over permutations, a permutation contributes only if it sends every
vertex to itself or to a neighbor. In a forest every edge is a bridge, so such a permutation is
an involution: following a longer cycle of the permutation would join the two ends of one of its
edges without using that edge. The involutions of this kind correspond to the matchings, and the
involution of a matching with `i` edges contributes `(-1) ^ i * X ^ (N - 2 * i)`.

## References

* O. J. Heilmann, E. H. Lieb, *Theory of monomer-dimer systems*, Communications in Mathematical
  Physics 25 (1972).
* C. D. Godsil, I. Gutman, *On the matching polynomial of a graph*, Algebraic Methods in Graph
  Theory, Colloquia Mathematica Societatis János Bolyai 25 (1981).
* The involution step uses the bridge argument of
  `SimpleGraph.acyclic_perm_support_isInvolution` in Carles Marín's Apache-2.0 project
  `godsil-gutman-lean` (`MSS/ForestRealRooted.lean`, lines 69–157, at commit
  `9614b005907e423a34cf61c4f71411a341ca30ce`),
  <https://github.com/karlesmarin/godsil-gutman-lean/blob/9614b005907e423a34cf61c4f71411a341ca30ce/MSS/ForestRealRooted.lean>.
  This argument is formalized here using iterates of the permutation.
-/

@[expose] public section

open Finset Polynomial

namespace SimpleGraph

variable {V : Type*}

namespace Subgraph

variable {G : SimpleGraph V}

/-- **A matching has twice as many vertices as edges.** If `M` is a matching of a graph on a
finite vertex type, then `M` has `2 * M.edgeSet.ncard` vertices. -/
theorem IsMatching.ncard_verts_eq_two_mul_ncard_edgeSet [Finite V] {M : G.Subgraph}
    (hM : M.IsMatching) : M.verts.ncard = 2 * M.edgeSet.ncard := by
  classical
  have := Fintype.ofFinite V
  have hdeg (v : V) : M.spanningCoe.degree v = if v ∈ M.verts then 1 else 0 := by
    split_ifs with hv
    · exact SimpleGraph.degree_eq_one_iff_existsUnique_adj.mpr (hM hv)
    · rw [SimpleGraph.degree_eq_zero_iff_notMem_support]
      rintro ⟨w, hw⟩
      exact hv (M.edge_vert hw)
  have hsum := M.spanningCoe.sum_degrees_eq_twice_card_edges
  simp only [hdeg, Finset.sum_boole, Nat.cast_id] at hsum
  have h1 : M.verts.ncard = #{v | v ∈ M.verts} := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext v
    simp
  have h2 : M.edgeSet.ncard = #M.spanningCoe.edgeFinset := by
    rw [← Set.ncard_coe_finset, coe_edgeFinset, edgeSet_spanningCoe]
  rw [h1, h2, hsum]

end Subgraph

variable (G : SimpleGraph V)

/-- **The number of matchings with no edges is one.** On a finite vertex type, exactly one
matching of `G` has no edges. -/
theorem card_isMatching_ncard_edgeSet_zero [Finite V] :
    Nat.card {M : G.Subgraph // M.IsMatching ∧ M.edgeSet.ncard = 0} = 1 := by
  rw [Nat.card_eq_one_iff_exists]
  refine ⟨⟨⊥, fun v hv => by simp at hv, by simp⟩, fun ⟨M, hM, h0⟩ => ?_⟩
  have hE : M.edgeSet = ∅ := (Set.ncard_eq_zero (Set.toFinite _)).mp h0
  refine Subtype.ext (Subgraph.ext ?_ ?_)
  · rw [hM.verts_eq_biUnion_edgeSet, hE]
    simp
  · funext v w
    apply propext
    refine ⟨fun h => ?_, fun h => h.elim⟩
    have : s(v, w) ∈ M.edgeSet := h
    simp [hE] at this

/-- **The one-edge matching count equals the edge count.** The `Nat.card` of matchings of `G`
with exactly one edge is `G.edgeSet.ncard`. Both cardinalities are zero when the sets are
infinite. -/
theorem card_isMatching_ncard_edgeSet_one :
    Nat.card {M : G.Subgraph // M.IsMatching ∧ M.edgeSet.ncard = 1} = G.edgeSet.ncard := by
  have hinj : Set.InjOn Subgraph.edgeSet {M : G.Subgraph | M.IsMatching ∧ M.edgeSet.ncard = 1} :=
    Subgraph.IsMatching.injOn_edgeSet.mono fun M (hM : M.IsMatching ∧ M.edgeSet.ncard = 1) => hM.1
  change Nat.card {M : G.Subgraph | M.IsMatching ∧ M.edgeSet.ncard = 1} = _
  rw [Nat.card_coe_set_eq, ← hinj.ncard_image,
    ← Set.ncard_image_of_injective G.edgeSet Set.singleton_injective]
  congr 1
  ext s
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨M, ⟨hM, h1⟩, rfl⟩
    obtain ⟨e, he⟩ := Set.ncard_eq_one.mp h1
    exact ⟨e, M.edgeSet_subset (he ▸ rfl), he.symm⟩
  · rintro ⟨e, he, rfl⟩
    induction e using Sym2.ind with
    | _ v w =>
      have hvw : G.Adj v w := he
      exact ⟨G.subgraphOfAdj hvw, ⟨Subgraph.IsMatching.subgraphOfAdj hvw, by
        rw [edgeSet_subgraphOfAdj, Set.ncard_singleton]⟩, edgeSet_subgraphOfAdj hvw⟩

/-- **No matching has more than `N / 2` edges.** On a finite vertex type with `N` vertices, there
is no matching of `G` with `k` edges when `N < 2 * k`. -/
theorem card_isMatching_ncard_edgeSet_eq_zero_of_lt [Finite V] {k : ℕ}
    (hk : Nat.card V < 2 * k) :
    Nat.card {M : G.Subgraph // M.IsMatching ∧ M.edgeSet.ncard = k} = 0 := by
  have : IsEmpty {M : G.Subgraph // M.IsMatching ∧ M.edgeSet.ncard = k} := by
    refine ⟨fun ⟨M, hM, hMk⟩ => ?_⟩
    have h1 := hM.ncard_verts_eq_two_mul_ncard_edgeSet
    have h2 := Set.ncard_le_card M.verts
    omega
  exact Nat.card_of_isEmpty

/-- **The matching polynomial of a graph.** For a simple graph `G` on a finite vertex type with
`N = Fintype.card V` vertices, let `m i` be the number of matchings of `G` with `i` edges, that
is, of subgraphs `M` of `G` with `M.IsMatching` and `M.edgeSet.ncard = i` (so `m 0 = 1`). The
matching polynomial of `G` is the integer polynomial
`∑ i ∈ range (N / 2 + 1), (-1) ^ i * m i * X ^ (N - 2 * i)`. -/
noncomputable def matchingPolynomial [Fintype V] : ℤ[X] :=
  ∑ i ∈ range (Fintype.card V / 2 + 1),
    (-1) ^ i * (Nat.card {M : G.Subgraph // M.IsMatching ∧ M.edgeSet.ncard = i} : ℤ[X]) *
      X ^ (Fintype.card V - 2 * i)

/-- **The matching polynomial as a sum over all edge counts.** The defining sum of
`G.matchingPolynomial` may run over any range `range n` with `N / 2 < n`, where
`N = Fintype.card V`: the terms with `i > N / 2` vanish because there is no matching with
`i` edges. -/
theorem matchingPolynomial_eq_sum_range [Fintype V] {n : ℕ} (hn : Fintype.card V / 2 < n) :
    G.matchingPolynomial = ∑ i ∈ range n,
      (-1) ^ i * (Nat.card {M : G.Subgraph // M.IsMatching ∧ M.edgeSet.ncard = i} : ℤ[X]) *
        X ^ (Fintype.card V - 2 * i) := by
  rw [matchingPolynomial]
  refine Finset.sum_subset (range_subset_range.mpr (by omega)) fun i hi hi' => ?_
  rw [mem_range] at hi'
  rw [card_isMatching_ncard_edgeSet_eq_zero_of_lt G (by rw [Nat.card_eq_fintype_card]; omega)]
  simp

private theorem matchingPolynomial_term (i d : ℕ) :
    (-1) ^ i * (Nat.card {M : G.Subgraph // M.IsMatching ∧ M.edgeSet.ncard = i} : ℤ[X]) *
        X ^ d =
      C ((-1) ^ i * (Nat.card {M : G.Subgraph // M.IsMatching ∧ M.edgeSet.ncard = i} : ℤ)) *
        X ^ d := by
  simp

/-- **Coefficients of the matching polynomial.** For `2 * k ≤ N`, where `N = Fintype.card V`, the
coefficient of `X ^ (N - 2 * k)` in `G.matchingPolynomial` is `(-1) ^ k` times the number of
matchings of `G` with `k` edges. -/
theorem coeff_matchingPolynomial [Fintype V] {k : ℕ} (hk : 2 * k ≤ Fintype.card V) :
    G.matchingPolynomial.coeff (Fintype.card V - 2 * k) =
      (-1) ^ k * Nat.card {M : G.Subgraph // M.IsMatching ∧ M.edgeSet.ncard = k} := by
  simp_rw [matchingPolynomial, matchingPolynomial_term, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single k]
  · simp
  · intro i hi hik
    rw [mem_range] at hi
    rw [ite_eq_right]
    omega
  · intro hk'
    rw [mem_range] at hk'
    omega

private theorem coeff_matchingPolynomial_card [Fintype V] :
    G.matchingPolynomial.coeff (Fintype.card V) = 1 := by
  have h := G.coeff_matchingPolynomial (k := 0) (by omega)
  rw [card_isMatching_ncard_edgeSet_zero] at h
  simpa using h

private theorem natDegree_matchingPolynomial_le [Fintype V] :
    G.matchingPolynomial.natDegree ≤ Fintype.card V := by
  rw [matchingPolynomial]
  refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
  rw [matchingPolynomial_term]
  exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le _ _)

/-- **The matching polynomial is monic.** For a graph on a finite vertex type, the leading
coefficient of `G.matchingPolynomial` is `1`. -/
theorem matchingPolynomial_monic [Fintype V] : G.matchingPolynomial.Monic :=
  monic_of_natDegree_le_of_coeff_eq_one _ G.natDegree_matchingPolynomial_le
    G.coeff_matchingPolynomial_card

/-- **The degree of the matching polynomial is the number of vertices.** For a graph on a finite
vertex type, `G.matchingPolynomial` has degree `Fintype.card V`. -/
theorem natDegree_matchingPolynomial [Fintype V] :
    G.matchingPolynomial.natDegree = Fintype.card V :=
  le_antisymm G.natDegree_matchingPolynomial_le
    (le_natDegree_of_ne_zero (by rw [G.coeff_matchingPolynomial_card]; exact one_ne_zero))

/-! ### The forest identity -/

section Forest

variable {G}

/-- A permutation of the vertices that moves every vertex to itself or to a neighbor is an
involution when the graph is a forest. -/
private theorem apply_apply_eq_of_isAcyclic [Finite V] (hG : G.IsAcyclic) {σ : Equiv.Perm V}
    (hσ : ∀ v, σ v ≠ v → G.Adj v (σ v)) (x : V) : σ (σ x) = x := by
  by_contra hx2
  have hx1 : σ x ≠ x := fun h => hx2 (by rw [h, h])
  have hkx : (⇑σ)^[Function.minimalPeriod σ x] x = x := Function.iterate_minimalPeriod
  have hkpos : 0 < Function.minimalPeriod σ x := by
    refine Function.IsPeriodicPt.minimalPeriod_pos (orderOf_pos σ) ?_
    change (⇑σ)^[orderOf σ] x = x
    rw [← Equiv.Perm.coe_pow, pow_orderOf_eq_one, Equiv.Perm.coe_one, id]
  have hk1 : Function.minimalPeriod σ x ≠ 1 :=
    fun h => hx1 (Function.minimalPeriod_eq_one_iff_isFixedPt.mp h)
  have hinj := Function.iterate_injOn_Iio_minimalPeriod (f := ⇑σ) (x := x)
  -- After the first one, the steps along the orbit of `x` avoid the edge `s(x, σ x)`.
  have hstep : ∀ j, 1 ≤ j → j < Function.minimalPeriod σ x →
      (G.deleteEdges {s(x, σ x)}).Adj ((⇑σ)^[j] x) ((⇑σ)^[j + 1] x) := by
    intro j hj1 hjk
    rw [deleteEdges_adj, Set.mem_singleton_iff, Function.iterate_succ_apply']
    refine ⟨hσ _ fun h => hx1 ?_, fun h => ?_⟩
    · have : (⇑σ)^[j] (σ x) = (⇑σ)^[j] x := by
        rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', h]
      exact σ.injective.iterate j this
    · rcases Sym2.eq_iff.mp h with ⟨h1, -⟩ | ⟨h1, h2⟩
      · have : j = 0 := hinj (Set.mem_Iio.mpr hjk) (Set.mem_Iio.mpr hkpos) (by simpa using h1)
        omega
      · have hj : j = 1 :=
          hinj (Set.mem_Iio.mpr hjk) (Set.mem_Iio.mpr (by omega)) (by simpa using h1)
        subst hj
        exact hx2 (by simpa using h2)
  have hreach : ∀ j, 1 ≤ j → j ≤ Function.minimalPeriod σ x →
      (G.deleteEdges {s(x, σ x)}).Reachable ((⇑σ)^[1] x) ((⇑σ)^[j] x) := by
    intro j hj1
    induction j, hj1 using Nat.le_induction with
    | base => exact fun _ => Reachable.refl _
    | succ j hj ih => exact fun hjk => (ih (by omega)).trans (hstep j hj (by omega)).reachable
  have hbridge := isAcyclic_iff_forall_adj_isBridge.mp hG (hσ x hx1)
  rw [isBridge_iff] at hbridge
  apply hbridge
  have := hreach _ hkpos le_rfl
  rw [hkx, Function.iterate_one] at this
  exact this.symm

/-- The subgraph of `G` whose edges join `v` to `σ v`. -/
private def permSubgraph (G : SimpleGraph V) (σ : Equiv.Perm V) : G.Subgraph where
  verts := {v | ∃ w, G.Adj v w ∧ (σ v = w ∨ σ w = v)}
  Adj v w := G.Adj v w ∧ (σ v = w ∨ σ w = v)
  adj_sub h := h.1
  edge_vert h := ⟨_, h⟩
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩

private theorem permSubgraph_adj {σ : Equiv.Perm V} (hσ : ∀ v, σ v ≠ v → G.Adj v (σ v))
    (hinv : ∀ v, σ (σ v) = v) {v w : V} : (permSubgraph G σ).Adj v w ↔ σ v = w ∧ v ≠ w := by
  refine ⟨fun ⟨hvw, h⟩ => ⟨?_, hvw.ne⟩, fun ⟨h, hne⟩ => ⟨?_, Or.inl h⟩⟩
  · rcases h with h | h
    · exact h
    · rw [← h, hinv]
  · subst h
    exact hσ v (Ne.symm hne)

private theorem mem_permSubgraph_verts {σ : Equiv.Perm V}
    (hσ : ∀ v, σ v ≠ v → G.Adj v (σ v)) (hinv : ∀ v, σ (σ v) = v) {v : V} :
    v ∈ (permSubgraph G σ).verts ↔ σ v ≠ v := by
  refine ⟨fun ⟨w, h⟩ => ?_, fun h => ⟨σ v, (permSubgraph_adj hσ hinv).mpr ⟨rfl, Ne.symm h⟩⟩⟩
  obtain ⟨h1, h2⟩ := (permSubgraph_adj hσ hinv).mp h
  rw [h1]
  exact Ne.symm h2

private theorem permSubgraph_isMatching {σ : Equiv.Perm V}
    (hσ : ∀ v, σ v ≠ v → G.Adj v (σ v)) (hinv : ∀ v, σ (σ v) = v) :
    (permSubgraph G σ).IsMatching := by
  intro v hv
  rw [mem_permSubgraph_verts hσ hinv] at hv
  refine ⟨σ v, (permSubgraph_adj hσ hinv).mpr ⟨rfl, Ne.symm hv⟩, fun w hw => ?_⟩
  exact ((permSubgraph_adj hσ hinv).mp hw).1.symm

variable [Fintype V] [DecidableEq V]

private theorem two_mul_ncard_edgeSet_permSubgraph {σ : Equiv.Perm V}
    (hσ : ∀ v, σ v ≠ v → G.Adj v (σ v)) (hinv : ∀ v, σ (σ v) = v) :
    2 * (permSubgraph G σ).edgeSet.ncard = #σ.supportFinset := by
  rw [← (permSubgraph_isMatching hσ hinv).ncard_verts_eq_two_mul_ncard_edgeSet,
    ← Set.ncard_coe_finset]
  congr 1
  ext v
  rw [mem_permSubgraph_verts hσ hinv, Finset.mem_coe, Equiv.Perm.mem_supportFinset_iff]

private theorem sign_eq_of_involutive {σ : Equiv.Perm V} (hinv : ∀ v, σ (σ v) = v) :
    Equiv.Perm.sign σ = (-1) ^ (#σ.supportFinset / 2) := by
  have h2 : σ ^ 2 = 1 := Equiv.ext fun v => by simpa [sq] using hinv v
  rw [Equiv.Perm.sign_of_pow_two_eq_one h2, Equiv.Perm.card_fixedPoints,
    Equiv.Perm.sum_cycleType, Nat.sub_sub_self (Finset.card_le_univ _)]

variable [DecidableRel G.Adj]

private theorem charmatrix_adjMatrix_apply (v w : V) :
    (G.adjMatrix ℤ).charmatrix v w = if v = w then X else if G.Adj v w then -1 else 0 := by
  by_cases h : v = w
  · subst h
    simp
  · rw [Matrix.charmatrix_apply_ne _ _ _ h, ite_eq_right h, adjMatrix_apply]
    split_ifs <;> simp

private theorem prod_charmatrix_eq_zero {σ : Equiv.Perm V}
    (h : ¬ ∀ v, σ v ≠ v → G.Adj v (σ v)) :
    ∏ v, (G.adjMatrix ℤ).charmatrix (σ v) v = 0 := by
  obtain ⟨v, hv⟩ := not_forall.mp h
  obtain ⟨hv, hadj⟩ := not_imp.mp hv
  refine Finset.prod_eq_zero (Finset.mem_univ v) ?_
  rw [charmatrix_adjMatrix_apply, ite_eq_right hv, ite_eq_right fun h => hadj h.symm]

private theorem prod_charmatrix_of_adj {σ : Equiv.Perm V} (hσ : ∀ v, σ v ≠ v → G.Adj v (σ v)) :
    ∏ v, (G.adjMatrix ℤ).charmatrix (σ v) v =
      (-1) ^ #σ.supportFinset * X ^ (Fintype.card V - #σ.supportFinset) := by
  have hentry (v : V) : (G.adjMatrix ℤ).charmatrix (σ v) v = if σ v = v then X else -1 := by
    rw [charmatrix_adjMatrix_apply]
    by_cases h : σ v = v
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h, ite_eq_left (hσ v h).symm]
  have hcard := Finset.card_filter_add_card_filter_not (s := (univ : Finset V)) (fun v => σ v = v)
  have hsupp : #({v ∈ (univ : Finset V) | ¬σ v = v}) = #σ.supportFinset := rfl
  rw [hsupp, card_univ] at hcard
  simp_rw [hentry]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, hsupp, mul_comm]
  congr 2
  omega

private theorem term_eq {σ : Equiv.Perm V} (hσ : ∀ v, σ v ≠ v → G.Adj v (σ v))
    (hinv : ∀ v, σ (σ v) = v) :
    ((Equiv.Perm.sign σ : ℤ) : ℤ[X]) * ∏ v, (G.adjMatrix ℤ).charmatrix (σ v) v =
      (-1) ^ (permSubgraph G σ).edgeSet.ncard *
        X ^ (Fintype.card V - 2 * (permSubgraph G σ).edgeSet.ncard) := by
  rw [prod_charmatrix_of_adj hσ, sign_eq_of_involutive hinv,
    ← two_mul_ncard_edgeSet_permSubgraph hσ hinv]
  simp [pow_mul]

open Classical in
/-- **The matching polynomial as a sum over matching subgraphs.** For a simple graph `G` on a
finite vertex type with `N` vertices, sum `(-1) ^ i * X ^ (N - 2 * i)` over its matching
subgraphs, where `i` is the number of edges in the subgraph. -/
theorem matchingPolynomial_eq_sum_isMatching :
    G.matchingPolynomial = ∑ M ∈ univ.filter (fun M : G.Subgraph => M.IsMatching),
      (-1) ^ M.edgeSet.ncard * X ^ (Fintype.card V - 2 * M.edgeSet.ncard) := by
  have hmaps : ∀ M ∈ univ.filter (fun M : G.Subgraph => M.IsMatching),
      M.edgeSet.ncard ∈ range (Fintype.card V / 2 + 1) := by
    intro M hM
    have h1 := (Finset.mem_filter.mp hM).2.ncard_verts_eq_two_mul_ncard_edgeSet
    have h2 := Set.ncard_le_card M.verts
    rw [Nat.card_eq_fintype_card] at h2
    rw [mem_range]
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, matchingPolynomial]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk : ∀ M ∈ {M ∈ univ.filter (fun M : G.Subgraph => M.IsMatching) | M.edgeSet.ncard = k},
      (-1 : ℤ[X]) ^ M.edgeSet.ncard * X ^ (Fintype.card V - 2 * M.edgeSet.ncard) =
        (-1) ^ k * X ^ (Fintype.card V - 2 * k) := fun M hM => by
    rw [(Finset.mem_filter.mp hM).2]
  rw [Finset.sum_congr rfl hk, Finset.sum_const, Finset.filter_filter, nsmul_eq_mul,
    Nat.card_eq_fintype_card, Fintype.card_subtype]
  ring

open Classical in
-- The surviving determinant terms correspond to matchings. This bijection does not
-- require acyclicity: the forest and random-signing arguments discard other terms differently.
private theorem involution_sum_eq_matchingPolynomial :
    (∑ σ ∈ univ.filter (fun σ : Equiv.Perm V =>
        (∀ v, σ v ≠ v → G.Adj v (σ v)) ∧ ∀ v, σ (σ v) = v),
      ((Equiv.Perm.sign σ : ℤ) : ℤ[X]) * ∏ v, (G.adjMatrix ℤ).charmatrix (σ v) v) =
      G.matchingPolynomial := by
  rw [matchingPolynomial_eq_sum_isMatching]
  refine Finset.sum_nbij (permSubgraph G) (fun σ hσ => ?_) (fun σ₁ hσ₁ σ₂ hσ₂ heq => ?_)
    (fun M hM => ?_) (fun σ hσ => ?_)
  · obtain ⟨hs, hi⟩ := (Finset.mem_filter.mp hσ).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, permSubgraph_isMatching hs hi⟩
  · obtain ⟨h₁, i₁⟩ := (Finset.mem_filter.mp hσ₁).2
    obtain ⟨h₂, i₂⟩ := (Finset.mem_filter.mp hσ₂).2
    ext v
    by_cases hv : σ₁ v = v
    · by_contra hne
      have hadj : (permSubgraph G σ₂).Adj v (σ₂ v) :=
        (permSubgraph_adj h₂ i₂).mpr ⟨rfl, fun h => hne (hv.trans h)⟩
      rw [← heq] at hadj
      exact hne ((permSubgraph_adj h₁ i₁).mp hadj).1
    · have hadj : (permSubgraph G σ₁).Adj v (σ₁ v) :=
        (permSubgraph_adj h₁ i₁).mpr ⟨rfl, Ne.symm hv⟩
      rw [heq] at hadj
      exact ((permSubgraph_adj h₂ i₂).mp hadj).1.symm
  · have hM : M.IsMatching := (Finset.mem_filter.mp hM).2
    -- the partner of a matched vertex, and the vertex itself otherwise
    let f : V → V := fun v => if h : ∃ w, M.Adj v w then h.choose else v
    have hf_adj {v : V} (h : ∃ w, M.Adj v w) : M.Adj v (f v) := by
      simp only [f, dite_eq_left h]
      exact h.choose_spec
    have hf_eq {v w : V} (h : M.Adj v w) : f v = w :=
      (hM (M.edge_vert h)).unique (hf_adj ⟨w, h⟩) h
    have hf_not {v : V} (h : ¬ ∃ w, M.Adj v w) : f v = v := by
      simp only [f, dite_eq_right h]
    have hinvol : Function.Involutive f := by
      intro v
      by_cases h : ∃ w, M.Adj v w
      · exact hf_eq (hf_adj h).symm
      · rw [hf_not h, hf_not h]
    let σ := Function.Involutive.toPerm f hinvol
    have hσ_apply (v : V) : σ v = f v := rfl
    have hgood : ∀ v, σ v ≠ v → G.Adj v (σ v) := by
      intro v hv
      rw [hσ_apply] at hv ⊢
      by_cases h : ∃ w, M.Adj v w
      · exact M.adj_sub (hf_adj h)
      · exact absurd (hf_not h) hv
    have hinv : ∀ v, σ (σ v) = v := hinvol
    refine ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgood, hinv⟩, Subgraph.ext ?_ ?_⟩
    · ext v
      rw [mem_permSubgraph_verts hgood hinv, hσ_apply]
      constructor
      · intro hv
        by_cases h : ∃ w, M.Adj v w
        · exact M.edge_vert (hf_adj h)
        · exact absurd (hf_not h) hv
      · intro hv
        obtain ⟨w, hw, -⟩ := hM hv
        rw [hf_eq hw]
        exact (M.adj_sub hw).ne.symm
    · funext v w
      apply propext
      rw [permSubgraph_adj hgood hinv, hσ_apply]
      constructor
      · rintro ⟨hvw, hne⟩
        by_cases h : ∃ u, M.Adj v u
        · rw [← hvw]
          exact hf_adj h
        · exact absurd ((hf_not h).symm.trans hvw) hne
      · intro h
        exact ⟨hf_eq h, (M.adj_sub h).ne⟩
  · obtain ⟨hs, hi⟩ := (Finset.mem_filter.mp hσ).2
    exact term_eq hs hi

/-- **For a forest, the matching polynomial is the characteristic polynomial.** If `G` is a
forest (`G.IsAcyclic`) on a finite vertex type, then `G.matchingPolynomial` equals the
characteristic polynomial `det (X • 1 - A)` of the adjacency matrix `A = G.adjMatrix ℤ`. -/
theorem IsAcyclic.matchingPolynomial_eq_charpoly (hG : G.IsAcyclic) :
    G.matchingPolynomial = (G.adjMatrix ℤ).charpoly := by
  classical
  rw [← involution_sum_eq_matchingPolynomial, Matrix.charpoly, Matrix.det_apply']
  apply Finset.sum_filter_of_ne
  intro σ _ hne
  have hs : ∀ v, σ v ≠ v → G.Adj v (σ v) := by
    by_contra h
    exact hne (by rw [prod_charmatrix_eq_zero h, mul_zero])
  exact ⟨hs, apply_apply_eq_of_isAcyclic hG hs⟩

end Forest

end SimpleGraph

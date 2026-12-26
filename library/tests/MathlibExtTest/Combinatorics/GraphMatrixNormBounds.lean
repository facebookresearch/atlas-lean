/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.GraphMatrixNormBounds
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Data.Fintype.CardEmbedding

/-! # Graph matrices of an edge, a path and an isolated vertex

For the shape of one edge with one boundary vertex on each side, the graph matrix is the `±1`
adjacency matrix of the ambient graph with zero diagonal, a minimum separator has one vertex and
no vertex is isolated, so `graphMatrix_norm_bound` bounds its norm by a constant times a power of
`log n` times `√n`. The middle vertex of a path separates its ends, a vertex shared by both
boundary tuples lies in every separator, and for one isolated vertex with empty boundary tuples
the graph matrix is the `1 × 1` matrix `n`.
-/

namespace MathlibExtTest.GraphMatrixNormBounds

open MathlibExt.Logic.GraphMatricesNormBoundsWanted
open scoped Matrix.Norms.L2Operator

/-- The tuple `(a)` of length one. -/
private def single {m : ℕ} (a : Fin m) : Fin 1 ↪ Fin m :=
  ⟨fun _ ↦ a, fun _ _ _ ↦ Subsingleton.elim _ _⟩

private theorem single_apply {m : ℕ} (a : Fin m) (i : Fin 1) : single a i = a := rfl

-- A present edge has sign `1` and an absent one `-1`.
example : edgeSign (SimpleGraph.edge (0 : Fin 3) 1) s(0, 1) = 1 ∧
    edgeSign (SimpleGraph.edge (0 : Fin 3) 1) s(1, 2) = -1 := by
  simp [edgeSign]

/-- The labelling `0 ↦ a`, `1 ↦ b` of the edge. -/
private def pair {n : ℕ} {a b : Fin n} (h : a ≠ b) : Fin 2 ↪ Fin n :=
  ⟨![a, b], by
    intro x y hxy
    fin_cases x <;> fin_cases y <;> simp_all [eq_comm]⟩

-- The graph matrix of the edge is the signed adjacency matrix with zero diagonal.
private theorem graphMatrix_edge (n : ℕ) (G : SimpleGraph (Fin n)) (I J : Fin 1 ↪ Fin n) :
    graphMatrix (⊤ : SimpleGraph (Fin 2)) (single 0) (single 1) n G I J =
      if I 0 = J 0 then 0 else edgeSign G s(I 0, J 0) := by
  simp only [graphMatrix, single_apply, Fin.forall_fin_one]
  by_cases h : I 0 = J 0
  · rw [ite_eq_left h]
    refine Finset.sum_eq_zero fun σ _ ↦ ite_eq_right ?_
    rintro ⟨h0, h1⟩
    exact absurd (σ.injective (h0.trans (h.trans h1.symm))) (by decide)
  · rw [ite_eq_right h, Finset.sum_eq_single (pair h)]
    · rw [ite_eq_left ⟨rfl, rfl⟩, Finset.prod_eq_single_of_mem s(0, 1) (by simp)]
      · rfl
      · intro e he hne
        induction e using Sym2.ind with
        | mk a b => fin_cases a <;> fin_cases b <;> simp_all [Sym2.eq_swap]
    · intro σ _ hσ
      refine ite_eq_right fun ⟨h0, h1⟩ ↦ hσ (Function.Embedding.ext fun a ↦ ?_)
      fin_cases a
      · exact h0
      · exact h1
    · simp

-- On the graph with the single edge `s(0, 1)` on `Fin 3`, rows `(0)` and columns `(1)`, `(2)`.
example : graphMatrix (⊤ : SimpleGraph (Fin 2)) (single 0) (single 1) 3 (SimpleGraph.edge 0 1)
      (single 0) (single 1) = 1 ∧
    graphMatrix (⊤ : SimpleGraph (Fin 2)) (single 0) (single 1) 3 (SimpleGraph.edge 0 1)
      (single 0) (single 2) = -1 ∧
    graphMatrix (⊤ : SimpleGraph (Fin 2)) (single 0) (single 1) 3 (SimpleGraph.edge 0 1)
      (single 0) (single 0) = 0 := by
  simp [graphMatrix_edge, single_apply, edgeSign]

-- `{0}` separates the ends of the edge, and the empty set does not.
private theorem minimumSeparatorSize_edge :
    minimumSeparatorSize (⊤ : SimpleGraph (Fin 2)) (single 0) (single 1) = 1 := by
  have hsep : IsSeparator (⊤ : SimpleGraph (Fin 2)) (single 0) (single 1) {0} :=
    fun _ _ hU _ _ ↦ hU (by simp [single_apply])
  have hnot : ¬ IsSeparator (⊤ : SimpleGraph (Fin 2)) (single 0) (single 1) ∅ := fun h ↦
    h 0 0 (Finset.notMem_empty _) (Finset.notMem_empty _)
      (SimpleGraph.Adj.reachable (by simp [single_apply]))
  refine le_antisymm (Nat.sInf_le ⟨{0}, hsep, rfl⟩) (Nat.one_le_iff_ne_zero.mpr fun h0 ↦ ?_)
  rcases Nat.sInf_eq_zero.mp h0 with ⟨S, hS, hcard⟩ | hempty
  · exact hnot (Finset.card_eq_zero.mp hcard ▸ hS)
  · exact Set.eq_empty_iff_forall_notMem.mp hempty 1 ⟨{0}, hsep, rfl⟩

-- Both vertices of the edge are boundary vertices.
private theorem isolatedVertices_edge :
    isolatedVertices (⊤ : SimpleGraph (Fin 2)) (single 0) (single 1) = ∅ := by
  ext w
  fin_cases w <;> simp [isolatedVertices, single_apply]

-- For the edge, the theorem bounds the signed adjacency matrix by `√n` up to a power of `log n`.
example : ∃ (C : ℝ) (k : ℕ), 0 < C ∧ ∀ ε : ℝ, 0 < ε →
    ∃ n₀ : ℕ, 2 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
      SimpleGraph.binomialRandom (Fin n) ⟨1 / 2, by norm_num⟩
        {G | C * Real.log n ^ k * √(n : ℝ) <
          ‖graphMatrix (⊤ : SimpleGraph (Fin 2)) (single 0) (single 1) n G‖} ≤
        ENNReal.ofReal ε := by
  have hexp : (((2 : ℕ) : ℝ) -
      (minimumSeparatorSize (⊤ : SimpleGraph (Fin 2)) (single 0) (single 1) : ℝ) +
      ((isolatedVertices (⊤ : SimpleGraph (Fin 2)) (single 0) (single 1)).card : ℝ)) / 2 =
      1 / 2 := by
    rw [minimumSeparatorSize_edge, isolatedVertices_edge]
    norm_num
  simpa only [hexp, ← Real.sqrt_eq_rpow] using
    graphMatrix_norm_bound (⊤ : SimpleGraph (Fin 2)) (single 0) (single 1)

-- The middle vertex of the path `0 - 1 - 2` separates its ends, and the empty set does not.
example : minimumSeparatorSize (SimpleGraph.pathGraph 3) (single 0) (single 2) = 1 := by
  have hsep : IsSeparator (SimpleGraph.pathGraph 3) (single 0) (single 2) {1} := by
    intro i j hU hV hreach
    obtain ⟨p⟩ := hreach
    cases p with
    | @cons _ x _ hadj _ =>
      obtain ⟨w, hw⟩ := x
      simp only [Set.mem_ofPred_eq, Finset.mem_singleton] at hw
      simp only [SimpleGraph.comap_adj, Function.Embedding.subtype_apply, single_apply,
        SimpleGraph.pathGraph_adj] at hadj
      fin_cases w <;> simp_all
  have hnot : ¬ IsSeparator (SimpleGraph.pathGraph 3) (single 0) (single 2) ∅ := by
    intro h
    refine h 0 0 (Finset.notMem_empty _) (Finset.notMem_empty _) ?_
    have h01 : (SimpleGraph.pathGraph 3 |>.induce {w | w ∉ (∅ : Finset (Fin 3))}).Adj
        ⟨0, Finset.notMem_empty _⟩ ⟨1, Finset.notMem_empty _⟩ := by
      simp [SimpleGraph.pathGraph_adj]
    have h12 : (SimpleGraph.pathGraph 3 |>.induce {w | w ∉ (∅ : Finset (Fin 3))}).Adj
        ⟨1, Finset.notMem_empty _⟩ ⟨2, Finset.notMem_empty _⟩ := by
      simp [SimpleGraph.pathGraph_adj]
    exact h01.reachable.trans h12.reachable
  refine le_antisymm (Nat.sInf_le ⟨{1}, hsep, rfl⟩) (Nat.one_le_iff_ne_zero.mpr fun h0 ↦ ?_)
  rcases Nat.sInf_eq_zero.mp h0 with ⟨S, hS, hcard⟩ | hempty
  · exact hnot (Finset.card_eq_zero.mp hcard ▸ hS)
  · exact Set.eq_empty_iff_forall_notMem.mp hempty 1 ⟨{1}, hsep, rfl⟩

-- A vertex shared by both boundary tuples lies in every separator, even with no edges.
example : minimumSeparatorSize (⊥ : SimpleGraph (Fin 2)) (single 0) (single 0) = 1 := by
  have hsep : IsSeparator (⊥ : SimpleGraph (Fin 2)) (single 0) (single 0) {0} :=
    fun _ _ hU _ _ ↦ hU (by simp [single_apply])
  have hnot : ¬ IsSeparator (⊥ : SimpleGraph (Fin 2)) (single 0) (single 0) ∅ := fun h ↦
    h 0 0 (Finset.notMem_empty _) (Finset.notMem_empty _) (SimpleGraph.Reachable.refl _)
  refine le_antisymm (Nat.sInf_le ⟨{0}, hsep, rfl⟩) (Nat.one_le_iff_ne_zero.mpr fun h0 ↦ ?_)
  rcases Nat.sInf_eq_zero.mp h0 with ⟨S, hS, hcard⟩ | hempty
  · exact hnot (Finset.card_eq_zero.mp hcard ▸ hS)
  · exact Set.eq_empty_iff_forall_notMem.mp hempty 1 ⟨{0}, hsep, rfl⟩

/-- The empty tuple. -/
private def emptyTuple {m : ℕ} : Fin 0 ↪ Fin m := Function.Embedding.ofIsEmpty

-- One isolated vertex outside empty boundary tuples: the graph matrix is the `1 × 1` matrix `n`.
example : isolatedVertices (⊥ : SimpleGraph (Fin 1)) emptyTuple emptyTuple = {0} := by
  ext w
  fin_cases w
  simp [isolatedVertices, SimpleGraph.IsIsolated]

example (n : ℕ) (G : SimpleGraph (Fin n)) (I J : Fin 0 ↪ Fin n) :
    graphMatrix (⊥ : SimpleGraph (Fin 1)) emptyTuple emptyTuple n G I J = n := by
  simp only [graphMatrix]
  rw [Finset.sum_eq_card_nsmul (b := (1 : ℝ)) fun σ _ ↦ ?_]
  · simp [Fintype.card_embedding_eq]
  · rw [ite_eq_left ⟨finZeroElim, finZeroElim⟩]
    exact Finset.prod_eq_one fun e he ↦ by simp at he

end MathlibExtTest.GraphMatrixNormBounds

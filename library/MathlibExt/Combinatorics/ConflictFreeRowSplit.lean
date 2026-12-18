/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.BinaryMatrix
public import MathlibExt.Combinatorics.Digraph.Branching
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Prod
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.Order.Lattice.Nat

/-!
# Conflict-free row splits are minimum uncovering branchings

Two columns of a binary matrix `M` are *in conflict* when three rows read `(1, 1)`, `(1, 0)` and
`(0, 1)` on them, and `M` is *conflict-free* when no two of its columns are in conflict. A *row
split* of `M` replaces every row `M i` by a set of binary rows whose bitwise OR is `M i`. The
minimum conflict-free row split problem asks for `γ(M)`, the least number of rows of a
conflict-free row split of `M`, and its distinct-rows variant for `η(M)`, the least number of
distinct rows of one. In the application to tumour phylogenies the rows of `M` are samples, which
may mix several clones, and its columns are mutations.

The *containment digraph* `D_M` has the distinct column supports of `M` as vertices and an arc
`u → v` whenever `u ⊂ v`. For a branching `B` of `D_M` (a set of arcs with at most one arc leaving
each vertex, `Digraph.IsBranching`), a pair `(r, v)` with `r ∈ v` is *`B`-uncovered* when `r` lies
in no in-neighbour of `v` in `B`; `U(B)` is the set of these pairs and `I(B)` the set of vertices
having an uncovered element. Then `β(M)` and `ζ(M)` are the least values of `|U(B)|` and `|I(B)|`
over the branchings `B` of `D_M`.

Hujdurović, Husić, Milanič, Rizzi and Tomescu (2018, Theorem 2.1) show that every branching `B`
gives a conflict-free row split, the `B`-split, with exactly `|U(B)|` rows and `|I(B)|` distinct
rows, and that every conflict-free row split gives a branching `B` with `|U(B)|` and `|I(B)|` at
most its numbers of rows and of distinct rows; so `γ(M) = β(M)` and `η(M) = ζ(M)`.

## Main definitions

* `Matrix.InConflict`, `Matrix.IsConflictFree`: conflicts between columns of a binary matrix.
* `Matrix.IsRowSplit M' M p`: `M'` is a row split of `M`, row `i'` of `M'` being a split row of
  row `p i'` of `M`.
* `Matrix.numDistinctRows`: the number of distinct rows of a matrix.
* `Matrix.containmentDigraph M`: the containment digraph `D_M` of the column supports of `M`.
* `Matrix.uncoveredPairs M B`, `Matrix.irreducibleVertices M B`: the sets `U(B)` and `I(B)`.
* `Matrix.branchingSplit M B`: the `B`-split `M^B` of `M`.
* `Matrix.minConflictFreeSplitRows`, `Matrix.minConflictFreeSplitDistinctRows`,
  `Matrix.minUncoveredPairs`, `Matrix.minIrreducibleVertices`: `γ(M)`, `η(M)`, `β(M)`, `ζ(M)`.

## Main results

* `Matrix.conflictFreeRowSplit_branching_correspondence`: Theorem 2.1 of the source without its
  running times: both constructions, and `γ(M) = β(M)` and `η(M) = ζ(M)`.
* `Matrix.isConflictFree_iff_laminar`: a binary matrix with finitely many rows is conflict-free
  exactly when its column supports are pairwise nested or disjoint.

## Reference

A. Hujdurović, E. Husić, M. Milanič, R. Rizzi and A. I. Tomescu, *Perfect phylogenies via
branchings in acyclic digraphs and a generalization of Dilworth's theorem*, ACM Transactions on
Algorithms 14 (2018), no. 2, Article 20, <https://doi.org/10.1145/3182178>
(arXiv:1701.05492): Definitions 1.1, 1.2, 2.1 and 2.2, Theorem 2.1, Lemmas 2.2 and 2.3.
-/

-- The source's running times, `O(kmn)` for the `B`-split and `O(mn + m'k² + k^ω)` for the
-- branching, are algorithmic and are not stated here; so the number `k` of distinct columns of
-- the source's statement does not appear either.

@[expose] public section

namespace Matrix

open Finset Relation

variable {ι ι' ι'' κ : Type*}

section Conflict

/-- Columns `j` and `j'` of a binary matrix `M` are **in conflict** when some three rows `r`,
`r'` and `r''` read `(true, true)`, `(true, false)` and `(false, true)` on the columns `(j, j')`:
the `3 × 2` submatrix `((1, 1), (1, 0), (0, 1))` of Hujdurović, Husić, Milanič, Rizzi and Tomescu
(2018), Definition 1.1. -/
def InConflict (M : Matrix ι κ Bool) (j j' : κ) : Prop :=
  ∃ r r' r'', M r j = true ∧ M r j' = true ∧ M r' j = true ∧ M r' j' = false ∧
    M r'' j = false ∧ M r'' j' = true

/-- A binary matrix `M` is **conflict-free** when no two of its columns are in conflict
(Hujdurović, Husić, Milanič, Rizzi and Tomescu 2018, Definition 1.1). -/
def IsConflictFree (M : Matrix ι κ Bool) : Prop :=
  ∀ j j', ¬ M.InConflict j j'

-- Deleting, duplicating or permuting rows keeps a matrix conflict-free.
theorem IsConflictFree.submatrix {M : Matrix ι κ Bool} (h : M.IsConflictFree) (f : ι'' → ι) :
    (M.submatrix f id).IsConflictFree := by
  rintro j j' ⟨r, r', r'', h₁, h₂, h₃, h₄, h₅, h₆⟩
  exact h j j' ⟨f r, f r', f r'', h₁, h₂, h₃, h₄, h₅, h₆⟩

end Conflict

section Supports

variable [Fintype ι]

-- Columns are in conflict exactly when their supports meet and neither contains the other.
theorem inConflict_iff [DecidableEq ι] {M : Matrix ι κ Bool} {j j' : κ} :
    M.InConflict j j' ↔ (M.colSupport j ∩ M.colSupport j').Nonempty ∧
      ¬ M.colSupport j ⊆ M.colSupport j' ∧ ¬ M.colSupport j' ⊆ M.colSupport j := by
  simp only [InConflict, Finset.Nonempty, mem_inter, mem_colSupport, not_subset,
    Bool.not_eq_true]
  constructor
  · rintro ⟨r, r', r'', h₁, h₂, h₃, h₄, h₅, h₆⟩
    exact ⟨⟨r, h₁, h₂⟩, ⟨r', h₃, h₄⟩, ⟨r'', h₆, h₅⟩⟩
  · rintro ⟨⟨r, h₁, h₂⟩, ⟨r', h₃, h₄⟩, ⟨r'', h₆, h₅⟩⟩
    exact ⟨r, r', r'', h₁, h₂, h₃, h₄, h₅, h₆⟩

-- A binary matrix is conflict-free exactly when its column supports form a laminar family:
-- any two of them are nested or disjoint (the source, Section 1).
theorem isConflictFree_iff_laminar {M : Matrix ι κ Bool} :
    M.IsConflictFree ↔ ∀ j j', M.colSupport j ⊆ M.colSupport j' ∨
      M.colSupport j' ⊆ M.colSupport j ∨ Disjoint (M.colSupport j) (M.colSupport j') := by
  classical
  refine forall₂_congr fun j j' => ?_
  rw [inConflict_iff, disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty]
  tauto

variable [DecidableEq ι] [Fintype κ]

/-- The set of the column supports of a binary matrix `M` with finitely many rows and columns,
each support counted once: the vertex set of the containment digraph of `M`. -/
def colSupports (M : Matrix ι κ Bool) : Finset (Finset ι) :=
  univ.image M.colSupport

-- Every column support is a vertex of the containment digraph.
theorem colSupport_mem_colSupports (M : Matrix ι κ Bool) (j : κ) :
    M.colSupport j ∈ M.colSupports :=
  mem_image_of_mem _ (mem_univ j)

-- The vertices of the containment digraph are the column supports.
theorem mem_colSupports {M : Matrix ι κ Bool} {v : Finset ι} :
    v ∈ M.colSupports ↔ ∃ j, M.colSupport j = v := by
  simp [colSupports]

end Supports

section RowSplit

/-- `M'` is a **row split** of the binary matrix `M` along `p` (Hujdurović, Husić, Milanič, Rizzi
and Tomescu 2018, Definition 1.2): every row `M i` of `M` is the bitwise OR of the rows `M' i'`
of `M'` with `p i' = i`, the *split rows* of row `i`; that is, `M i j = true` exactly when
`M' i' j = true` for some split row `i'` of row `i` (for `M'` with finitely many rows,
`isRowSplit_iff_eq_sup` restates this with the supremum in `κ → Bool`). The fibres of `p` play
the role of the source's partition `R_1, …, R_m` of the rows of `M'`. The source assumes that `M`
has no zero row; here the set of split rows of a zero row may be empty, while a nonzero row has
at least one split row (`IsRowSplit.exists_preimage`). -/
def IsRowSplit (M' : Matrix ι' κ Bool) (M : Matrix ι κ Bool) (p : ι' → ι) : Prop :=
  ∀ i j, M i j = true ↔ ∃ i', p i' = i ∧ M' i' j = true

-- A row split in the source's words: every row `M i` is the bitwise OR, the supremum in
-- `κ → Bool`, of its split rows.
theorem isRowSplit_iff_eq_sup [Fintype ι'] [DecidableEq ι] {M' : Matrix ι' κ Bool}
    {M : Matrix ι κ Bool} {p : ι' → ι} :
    M'.IsRowSplit M p ↔ ∀ i, M i = ({i' | p i' = i} : Finset ι').sup fun i' => M' i' := by
  refine forall_congr' fun i => ?_
  rw [funext_iff]
  refine forall_congr' fun j => ?_
  rw [Finset.sup_apply]
  -- on `Bool`, a finite supremum is `true = ⊤` exactly when one of its terms is
  have hsup : (({i' | p i' = i} : Finset ι').sup fun i' => M' i' j) = true ↔
      ∃ i' ∈ ({i' | p i' = i} : Finset ι'), M' i' j = true := Finset.sup_eq_top_iff
  constructor
  · intro h
    apply Bool.eq_iff_iff.2
    rw [hsup, h]
    simp
  · intro h
    rw [h, hsup]
    simp

-- A nonzero row of `M` has at least one split row: for a matrix with no zero row the fibres of
-- `p` are nonempty, as the blocks of the source's partition are.
theorem IsRowSplit.exists_preimage {M' : Matrix ι' κ Bool} {M : Matrix ι κ Bool} {p : ι' → ι}
    (h : M'.IsRowSplit M p) {i : ι} (hi : ∃ j, M i j = true) : ∃ i', p i' = i := by
  obtain ⟨j, hj⟩ := hi
  obtain ⟨i', hi', -⟩ := (h i j).1 hj
  exact ⟨i', hi'⟩

-- Reindexing the rows of a row split along an equivalence gives a row split.
theorem IsRowSplit.submatrix_equiv {M' : Matrix ι' κ Bool} {M : Matrix ι κ Bool} {p : ι' → ι}
    (h : M'.IsRowSplit M p) (e : ι'' ≃ ι') : (M'.submatrix e id).IsRowSplit M (p ∘ e) := by
  intro i j
  rw [h i j]
  constructor
  · rintro ⟨i', rfl, hi'⟩
    exact ⟨e.symm i', by simp, by simpa using hi'⟩
  · rintro ⟨k, rfl, hk⟩
    exact ⟨e k, rfl, hk⟩

/-- `γ(M)`, the optimum of the **minimum conflict-free row split** problem (MCRS) for a binary
matrix `M` (Hujdurović, Husić, Milanič, Rizzi and Tomescu 2018, Section 1): the infimum `sInf` of
the numbers `m'` of rows of the conflict-free row splits `M' : Matrix (Fin m') κ Bool` of `M`.
When `M` has finitely many rows and columns the infimum is attained, so `γ(M)` is the least
number of rows of a conflict-free row split of `M` (`exists_minConflictFreeSplitRows`). -/
noncomputable def minConflictFreeSplitRows (M : Matrix ι κ Bool) : ℕ :=
  sInf {m' | ∃ (M' : Matrix (Fin m') κ Bool) (p : Fin m' → ι),
    M'.IsRowSplit M p ∧ M'.IsConflictFree}

-- `γ(M)` is at most the number of rows of every conflict-free row split of `M`.
theorem minConflictFreeSplitRows_le {M : Matrix ι κ Bool} {m' : ℕ} {M' : Matrix (Fin m') κ Bool}
    {p : Fin m' → ι} (hs : M'.IsRowSplit M p) (hcf : M'.IsConflictFree) :
    M.minConflictFreeSplitRows ≤ m' :=
  Nat.sInf_le ⟨M', p, hs, hcf⟩

end RowSplit

section DistinctRows

variable [Fintype κ]

/-- The **number of distinct rows** of a binary matrix `M'` with finitely many rows and columns:
the number of elements of the set of its rows `M' i'`, each a vector in `κ → Bool`. -/
def numDistinctRows [Fintype ι'] (M' : Matrix ι' κ Bool) : ℕ :=
  #(univ.image fun i' => M' i')

-- Reindexing the rows along an equivalence keeps the number of distinct rows.
theorem numDistinctRows_submatrix_equiv [Fintype ι'] [Fintype ι''] (M' : Matrix ι' κ Bool)
    (e : ι'' ≃ ι') : (M'.submatrix e id).numDistinctRows = M'.numDistinctRows := by
  unfold numDistinctRows
  congr 1
  refine Finset.ext fun f => ?_
  simp only [mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨e k, rfl⟩
  · rintro ⟨i', rfl⟩
    exact ⟨e.symm i', by ext; simp⟩

/-- `η(M)`, the optimum of the **minimum distinct conflict-free row split** problem (MDCRS) for a
binary matrix `M` with finitely many columns (Hujdurović, Husić, Milanič, Rizzi and Tomescu 2018,
Section 1): the infimum `sInf` of the numbers of distinct rows of the conflict-free row splits
`M' : Matrix (Fin m') κ Bool` of `M`. When `M` also has finitely many rows the infimum is
attained, so `η(M)` is the least number of distinct rows of a conflict-free row split of `M`
(`exists_minConflictFreeSplitDistinctRows`). -/
noncomputable def minConflictFreeSplitDistinctRows (M : Matrix ι κ Bool) : ℕ :=
  sInf {d | ∃ (m' : ℕ) (M' : Matrix (Fin m') κ Bool) (p : Fin m' → ι),
    M'.IsRowSplit M p ∧ M'.IsConflictFree ∧ M'.numDistinctRows = d}

-- `η(M)` is at most the number of distinct rows of every conflict-free row split of `M`.
theorem minConflictFreeSplitDistinctRows_le {M : Matrix ι κ Bool} {m' : ℕ}
    {M' : Matrix (Fin m') κ Bool} {p : Fin m' → ι} (hs : M'.IsRowSplit M p)
    (hcf : M'.IsConflictFree) : M.minConflictFreeSplitDistinctRows ≤ M'.numDistinctRows :=
  Nat.sInf_le ⟨m', M', p, hs, hcf, rfl⟩

end DistinctRows

section Branching

variable [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- The **containment digraph** `D_M` of a binary matrix `M` with finitely many rows and columns
(Hujdurović, Husić, Milanič, Rizzi and Tomescu 2018, Section 2): its vertices are the distinct
column supports of `M`, the elements of `M.colSupports`, and it has an arc `u → v` exactly when
`u ⊂ v`, proper inclusion. -/
def containmentDigraph (M : Matrix ι κ Bool) : Digraph M.colSupports where
  Adj u v := (u : Finset ι) ⊂ v

-- The arcs of the containment digraph are the proper inclusions.
@[simp]
theorem containmentDigraph_adj {M : Matrix ι κ Bool} {u v : M.colSupports} :
    M.containmentDigraph.Adj u v ↔ (u : Finset ι) ⊂ v :=
  Iff.rfl

instance (M : Matrix ι κ Bool) : DecidableRel M.containmentDigraph.Adj :=
  fun u v => inferInstanceAs (Decidable ((u : Finset ι) ⊂ v))

/-- The set `U(B)` of **`B`-uncovered pairs** of a binary matrix `M` with finitely many rows and
columns, for a digraph `B` on the vertices of the containment digraph `D_M`, in the source a
branching of `D_M` (Hujdurović, Husić, Milanič, Rizzi and Tomescu 2018, Section 2): the pairs
`(r, v)` of a row `r` of `M` and a vertex `v` of `D_M` with `r ∈ v` such that `r` lies in no
in-neighbour of `v` in `B`, that is, in no `u` with an arc `u → v` in `B`. -/
noncomputable def uncoveredPairs (M : Matrix ι κ Bool) (B : Digraph M.colSupports) :
    Finset (ι × M.colSupports) := by
  classical
  exact {x | x.1 ∈ (x.2 : Finset ι) ∧ ∀ u, B.Adj u x.2 → x.1 ∉ (u : Finset ι)}

/-- The set `I(B)` of **`B`-irreducible vertices** of a binary matrix `M` with finitely many rows
and columns, for a digraph `B` on the vertices of the containment digraph `D_M`, in the source a
branching of `D_M` (Hujdurović, Husić, Milanič, Rizzi and Tomescu 2018, Section 2): the vertices
`v` having an element `r ∈ v` that is uncovered in `v`, that is, that lies in no `u` with an arc
`u → v` in `B`. -/
noncomputable def irreducibleVertices (M : Matrix ι κ Bool) (B : Digraph M.colSupports) :
    Finset M.colSupports := by
  classical
  exact {v | ∃ r ∈ (v : Finset ι), ∀ u, B.Adj u v → r ∉ (u : Finset ι)}

/-- The **`B`-split** `M^B` of a binary matrix `M` with finitely many rows and columns, for a
digraph `B` on the vertices of the containment digraph `D_M`, in the source a branching of `D_M`
(Hujdurović, Husić, Milanič, Rizzi and Tomescu 2018, Definition 2.2): its rows are indexed by the
`B`-uncovered pairs `(r, v)`, and its entry in row `(r, v)` and column `j` is `true` exactly when
the support of column `j` is reachable from `v` along the arcs of `B`, `v` itself included. Row
`(r, v)` is meant as a split row of row `r` of `M`: for `B ≤ D_M`, `M^B` is a row split of `M`
along `(r, v) ↦ r` (`branchingSplit_isRowSplit`). -/
noncomputable def branchingSplit (M : Matrix ι κ Bool) (B : Digraph M.colSupports) :
    Matrix (M.uncoveredPairs B) κ Bool := by
  classical
  exact fun x j =>
    decide (ReflTransGen B.Adj x.1.2 ⟨M.colSupport j, M.colSupport_mem_colSupports j⟩)

/-- `β(M)`, the optimum of the **minimum uncovering branching** problem (MUB) for a binary matrix
`M` with finitely many rows and columns (Hujdurović, Husić, Milanič, Rizzi and Tomescu 2018,
Section 2): the infimum `sInf` of the numbers `|U(B)|` of `B`-uncovered pairs of the branchings
`B` of the containment digraph `D_M`. The infimum is attained, so `β(M)` is the least such number
(`exists_minUncoveredPairs`). -/
noncomputable def minUncoveredPairs (M : Matrix ι κ Bool) : ℕ :=
  sInf {u | ∃ B, M.containmentDigraph.IsBranching B ∧ #(M.uncoveredPairs B) = u}

/-- `ζ(M)`, the optimum of the **minimum irreducing branching** problem (MIB) for a binary matrix
`M` with finitely many rows and columns (Hujdurović, Husić, Milanič, Rizzi and Tomescu 2018,
Section 2): the infimum `sInf` of the numbers `|I(B)|` of `B`-irreducible vertices of the
branchings `B` of the containment digraph `D_M`. The infimum is attained, so `ζ(M)` is the least
such number (`exists_minIrreducibleVertices`). -/
noncomputable def minIrreducibleVertices (M : Matrix ι κ Bool) : ℕ :=
  sInf {z | ∃ B, M.containmentDigraph.IsBranching B ∧ #(M.irreducibleVertices B) = z}

variable (M : Matrix ι κ Bool)

-- Membership in `U(B)`.
theorem mem_uncoveredPairs {B : Digraph M.colSupports} {x : ι × M.colSupports} :
    x ∈ M.uncoveredPairs B ↔
      x.1 ∈ (x.2 : Finset ι) ∧ ∀ u, B.Adj u x.2 → x.1 ∉ (u : Finset ι) := by
  simp [uncoveredPairs]

-- Membership in `I(B)`.
theorem mem_irreducibleVertices {B : Digraph M.colSupports} {v : M.colSupports} :
    v ∈ M.irreducibleVertices B ↔
      ∃ r ∈ (v : Finset ι), ∀ u, B.Adj u v → r ∉ (u : Finset ι) := by
  simp [irreducibleVertices]

-- With decidable arcs, `U(B)` is a computable filter.
theorem uncoveredPairs_eq_filter (B : Digraph M.colSupports) [DecidableRel B.Adj] :
    M.uncoveredPairs B = ({x : ι × M.colSupports |
      x.1 ∈ (x.2 : Finset ι) ∧ ∀ u, B.Adj u x.2 → x.1 ∉ (u : Finset ι)} : Finset _) := by
  ext x
  rw [mem_uncoveredPairs, mem_filter]
  simp

-- With decidable arcs, `I(B)` is a computable filter.
theorem irreducibleVertices_eq_filter (B : Digraph M.colSupports) [DecidableRel B.Adj] :
    M.irreducibleVertices B = ({v : M.colSupports |
      ∃ r ∈ (v : Finset ι), ∀ u, B.Adj u v → r ∉ (u : Finset ι)} : Finset _) := by
  ext v
  rw [mem_irreducibleVertices, mem_filter]
  simp

-- The entries of the `B`-split.
theorem branchingSplit_apply {B : Digraph M.colSupports} (x : M.uncoveredPairs B) (j : κ) :
    M.branchingSplit B x j = true ↔
      ReflTransGen B.Adj x.1.2 ⟨M.colSupport j, M.colSupport_mem_colSupports j⟩ := by
  simp [branchingSplit]

-- Along a subdigraph of the containment digraph, reachability implies inclusion.
theorem subset_of_reflTransGen {B : Digraph M.colSupports} (hB : B ≤ M.containmentDigraph)
    {u v : M.colSupports} (h : ReflTransGen B.Adj u v) : (u : Finset ι) ⊆ v := by
  induction h with
  | refl => exact subset_rfl
  | tail _ hbc ih => exact ih.trans (containmentDigraph_adj.1 (hB hbc)).subset

-- Every element `r` of a vertex `w` is uncovered in some vertex from which `w` is reachable.
theorem exists_mem_uncoveredPairs_reflTransGen {B : Digraph M.colSupports}
    (hB : B ≤ M.containmentDigraph) {r : ι} (w : M.colSupports) (hr : r ∈ (w : Finset ι)) :
    ∃ v, (r, v) ∈ M.uncoveredPairs B ∧ ReflTransGen B.Adj v w := by
  induction hn : #(w : Finset ι) using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    by_cases hcov : ∃ u, B.Adj u w ∧ r ∈ (u : Finset ι)
    · obtain ⟨u, huw, hru⟩ := hcov
      have hlt : #(u : Finset ι) < n := hn ▸ card_lt_card (containmentDigraph_adj.1 (hB huw))
      obtain ⟨v, hv, hvu⟩ := ih _ hlt u hru rfl
      exact ⟨v, hv, hvu.tail huw⟩
    · push Not at hcov
      exact ⟨w, (M.mem_uncoveredPairs).2 ⟨hr, hcov⟩, ReflTransGen.refl⟩

-- The source's Lemma 2.2, first part: for `B ≤ D_M`, the `B`-split is a row split of `M`, row
-- `(r, v)` being a split row of row `r`.
theorem branchingSplit_isRowSplit {B : Digraph M.colSupports} (hB : B ≤ M.containmentDigraph) :
    (M.branchingSplit B).IsRowSplit M (fun x => x.1.1) := by
  intro i j
  constructor
  · intro hij
    obtain ⟨v, hv, hvw⟩ := M.exists_mem_uncoveredPairs_reflTransGen hB
      ⟨M.colSupport j, M.colSupport_mem_colSupports j⟩ (mem_colSupport.2 hij)
    exact ⟨⟨(i, v), hv⟩, rfl, (M.branchingSplit_apply _ _).2 hvw⟩
  · rintro ⟨x, rfl, hxj⟩
    have hrv : x.1.1 ∈ (x.1.2 : Finset ι) := ((M.mem_uncoveredPairs).1 x.2).1
    exact mem_colSupport.1
      (M.subset_of_reflTransGen hB ((M.branchingSplit_apply _ _).1 hxj) hrv)

-- The source's Lemma 2.2, second part: when every vertex has at most one outgoing arc in `B`,
-- the `B`-split is conflict-free.
theorem branchingSplit_isConflictFree {B : Digraph M.colSupports}
    (hB : Relator.RightUnique B.Adj) : (M.branchingSplit B).IsConflictFree := by
  rintro j j' ⟨x, y, z, h₁, h₂, h₃, h₄, h₅, h₆⟩
  rw [M.branchingSplit_apply] at h₁ h₂ h₃ h₆
  rw [← Bool.not_eq_true, M.branchingSplit_apply] at h₄ h₅
  rcases ReflTransGen.total_of_right_unique hB h₁ h₂ with h | h
  · exact h₄ (h₃.trans h)
  · exact h₅ (h₆.trans h)

-- The source's Lemma 2.2, third part: for `B ≤ D_M`, the `B`-split has exactly `|I(B)|`
-- distinct rows.
theorem numDistinctRows_branchingSplit {B : Digraph M.colSupports}
    (hB : B ≤ M.containmentDigraph) :
    (M.branchingSplit B).numDistinctRows = #(M.irreducibleVertices B) := by
  classical
  -- the row of `M^B` at `(r, v)` depends on `v` only
  let g : M.colSupports → κ → Bool := fun v j =>
    decide (ReflTransGen B.Adj v ⟨M.colSupport j, M.colSupport_mem_colSupports j⟩)
  have hrow : ∀ x, M.branchingSplit B x = g x.1.2 := fun x => by
    funext j
    rw [Bool.eq_iff_iff, M.branchingSplit_apply]
    simp [g]
  have hvert : ∀ (u : M.colSupports) (j : κ), M.colSupport j = u →
      (⟨M.colSupport j, M.colSupport_mem_colSupports j⟩ : M.colSupports) = u :=
    fun u j h => Subtype.ext h
  have key : ∀ a b : M.colSupports, g a = g b → ReflTransGen B.Adj a b := by
    intro a b hab
    obtain ⟨jb, hjb⟩ := mem_colSupports.1 b.2
    have hb : g b jb = true := by simp [g, hvert b jb hjb, ReflTransGen.refl]
    rw [← hab] at hb
    simpa [g, hvert b jb hjb] using hb
  have hinj : Set.InjOn g (M.irreducibleVertices B : Set M.colSupports) := by
    intro a _ b _ hab
    exact Subtype.ext ((M.subset_of_reflTransGen hB (key a b hab)).antisymm
      (M.subset_of_reflTransGen hB (key b a hab.symm)))
  have himage : (univ.image fun x => M.branchingSplit B x) = (M.irreducibleVertices B).image g := by
    refine Finset.ext fun f => ?_
    simp only [mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨hr, hunc⟩ := (M.mem_uncoveredPairs).1 x.2
      exact ⟨x.1.2, (M.mem_irreducibleVertices).2 ⟨x.1.1, hr, hunc⟩, (hrow x).symm⟩
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨r, hr, hunc⟩ := (M.mem_irreducibleVertices).1 hv
      exact ⟨⟨(r, v), (M.mem_uncoveredPairs).2 ⟨hr, hunc⟩⟩, hrow _⟩
  rw [numDistinctRows, himage, card_image_of_injOn hinj]

-- The source's Theorem 2.1, first part: every branching `B` of `D_M` gives a conflict-free row
-- split of `M` with exactly `|U(B)|` rows and `|I(B)|` distinct rows (the `B`-split, with its
-- rows numbered).
theorem exists_rowSplit_of_isBranching {B : Digraph M.colSupports}
    (hB : M.containmentDigraph.IsBranching B) :
    ∃ (M' : Matrix (Fin #(M.uncoveredPairs B)) κ Bool) (p : Fin #(M.uncoveredPairs B) → ι),
      M'.IsRowSplit M p ∧ M'.IsConflictFree ∧
        M'.numDistinctRows = #(M.irreducibleVertices B) := by
  let e := (M.uncoveredPairs B).equivFin
  refine ⟨(M.branchingSplit B).submatrix e.symm id, (fun x => x.1.1) ∘ e.symm, ?_, ?_, ?_⟩
  · exact (M.branchingSplit_isRowSplit hB.le).submatrix_equiv e.symm
  · exact (M.branchingSplit_isConflictFree hB.rightUnique).submatrix e.symm
  · rw [numDistinctRows_submatrix_equiv, M.numDistinctRows_branchingSplit hB.le]

-- The source's Theorem 2.1, second part, with the branching made explicit (Lemma 2.3): for a
-- conflict-free row split `M'` of `M` and one column `c v` of `M` for each vertex `v` of `D_M`,
-- with support `s v` in `M'`, the digraph `B` with the arcs `u → v` such that `s u` is nonempty
-- and `s u ⊂ s v` with no `s w` strictly between them is a branching of `D_M` with `|U(B)|` at
-- most the number of rows of `M'` and `|I(B)|` at most its number of distinct rows.
theorem isBranching_of_isRowSplit_of_cols [Fintype ι'] {M' : Matrix ι' κ Bool} {p : ι' → ι}
    (hs : M'.IsRowSplit M p) (hcf : M'.IsConflictFree) (c : M.colSupports → κ)
    (hc : ∀ v, M.colSupport (c v) = v) (B : Digraph M.colSupports)
    (hBadj : ∀ u v, B.Adj u v ↔ ((M'.colSupport (c u)).Nonempty ∧
      M'.colSupport (c u) ⊂ M'.colSupport (c v) ∧
      ∀ w, ¬ (M'.colSupport (c u) ⊂ M'.colSupport (c w) ∧
        M'.colSupport (c w) ⊂ M'.colSupport (c v)))) :
    M.containmentDigraph.IsBranching B ∧ #(M.uncoveredPairs B) ≤ Fintype.card ι' ∧
      #(M.irreducibleVertices B) ≤ M'.numDistinctRows := by
  classical
  rw [isConflictFree_iff_laminar] at hcf
  let s : M.colSupports → Finset ι' := fun v => M'.colSupport (c v)
  have hsub : ∀ u v, s u ⊆ s v → (u : Finset ι) ⊆ v := by
    intro u v huv r hr
    rw [← hc u, mem_colSupport] at hr
    obtain ⟨i', rfl, hi'⟩ := (hs r (c u)).1 hr
    have hiv : i' ∈ s v := huv (mem_colSupport.2 hi')
    rw [← hc v, mem_colSupport]
    exact (hs (p i') (c v)).2 ⟨i', rfl, mem_colSupport.1 hiv⟩
  have hinj : ∀ u v, s u = s v → u = v := fun u v h =>
    Subtype.ext ((hsub u v h.le).antisymm (hsub v u h.ge))
  have nested : ∀ u v, (s u ∩ s v).Nonempty → s u ⊆ s v ∨ s v ⊆ s u := by
    intro u v hne
    rcases hcf (c u) (c v) with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd (disjoint_iff_inter_eq_empty.1 h) hne.ne_empty
  have hBle : B ≤ M.containmentDigraph := by
    intro u v huv
    obtain ⟨-, huv, -⟩ := (hBadj u v).1 huv
    exact Finset.ssubset_iff_subset_ne.2
      ⟨hsub u v huv.subset, fun h => huv.ne (by rw [Subtype.ext h])⟩
  have hBru : ∀ ⦃u v w⦄, B.Adj u v → B.Adj u w → v = w := by
    intro u v w huv huw
    obtain ⟨hne, huv, hmin⟩ := (hBadj u v).1 huv
    obtain ⟨-, huw, hmin'⟩ := (hBadj u w).1 huw
    have hvw : (s v ∩ s w).Nonempty := by
      obtain ⟨x, hx⟩ := hne
      exact ⟨x, mem_inter.2 ⟨huv.subset hx, huw.subset hx⟩⟩
    apply hinj
    rcases nested v w hvw with h | h
    · by_contra hne'
      exact hmin' v ⟨huv, Finset.ssubset_iff_subset_ne.2 ⟨h, hne'⟩⟩
    · by_contra hne'
      exact hmin w ⟨huw, Finset.ssubset_iff_subset_ne.2 ⟨h, Ne.symm hne'⟩⟩
  have hB : M.containmentDigraph.IsBranching B := ⟨hBle, hBru⟩
  -- strict inclusions between nonempty `s`-sets are paths of `B`
  have hpath : ∀ u v, (s u).Nonempty → s u ⊂ s v → TransGen B.Adj u v := by
    intro u v hne huv
    induction hn : #(s v) - #(s u) using Nat.strong_induction_on generalizing u v with
    | _ n ih =>
      by_cases hmid : ∃ w, s u ⊂ s w ∧ s w ⊂ s v
      · obtain ⟨w, huw, hwv⟩ := hmid
        have h₁ := card_lt_card huw
        have h₂ := card_lt_card hwv
        exact (ih _ (by omega) u w hne huw rfl).trans
          (ih _ (by omega) w v (hne.mono huw.subset) hwv rfl)
      · push Not at hmid
        exact TransGen.single ((hBadj u v).2 ⟨hne, huv, fun w hw => hmid w hw.1 hw.2⟩)
  have hmono : ∀ {u v}, ReflTransGen B.Adj u v → s u ⊆ s v := by
    intro u v h
    induction h with
    | refl => exact subset_rfl
    | tail _ hbc ih => exact ih.trans ((hBadj _ _).1 hbc).2.1.subset
  -- the source's key claim: a split row `i'` of `r` in the column of `v`, for `(r, v)` uncovered,
  -- has a `1` in the column of `x` exactly when `x` is reachable from `v` along `B`
  have hkey : ∀ (r : ι) (v : M.colSupports) (i' : ι'), (r, v) ∈ M.uncoveredPairs B → p i' = r →
      i' ∈ s v → ∀ x, i' ∈ s x ↔ ReflTransGen B.Adj v x := by
    intro r v i' hrv hpi hiv x
    constructor
    · intro hix
      rcases nested x v ⟨i', mem_inter.2 ⟨hix, hiv⟩⟩ with hxv | hvx
      · by_cases heq : s x = s v
        · obtain rfl := hinj x v heq
          exact ReflTransGen.refl
        · exfalso
          obtain ⟨y, hxy, hyv⟩ :=
            TransGen.tail'_iff.1 (hpath x v ⟨i', hix⟩ (Finset.ssubset_iff_subset_ne.2 ⟨hxv, heq⟩))
          have hrx : r ∈ (x : Finset ι) := by
            rw [← hc x, mem_colSupport, ← hpi]
            exact (hs (p i') (c x)).2 ⟨i', rfl, mem_colSupport.1 hix⟩
          exact ((M.mem_uncoveredPairs).1 hrv).2 y hyv (M.subset_of_reflTransGen hBle hxy hrx)
      · by_cases heq : s v = s x
        · obtain rfl := hinj v x heq
          exact ReflTransGen.refl
        · exact (hpath v x ⟨i', hiv⟩ (Finset.ssubset_iff_subset_ne.2 ⟨hvx, heq⟩)).to_reflTransGen
    · intro hvx
      exact hmono hvx hiv
  -- a split row for each uncovered pair
  have hex : ∀ x : M.uncoveredPairs B, ∃ i', p i' = x.1.1 ∧ i' ∈ s x.1.2 := by
    intro x
    have hrv : x.1.1 ∈ (x.1.2 : Finset ι) := ((M.mem_uncoveredPairs).1 x.2).1
    rw [← hc x.1.2, mem_colSupport] at hrv
    obtain ⟨i', hpi, hi'⟩ := (hs x.1.1 (c x.1.2)).1 hrv
    exact ⟨i', hpi, mem_colSupport.2 hi'⟩
  choose φ hφp hφs using hex
  -- the row of `φ x` on the chosen columns determines the vertex of `x`
  have hvert : ∀ x y : M.uncoveredPairs B, (∀ k, M' (φ x) (c k) = M' (φ y) (c k)) →
      x.1.2 = y.1.2 := by
    intro x y h
    have hxy : ReflTransGen B.Adj x.1.2 y.1.2 := by
      refine (hkey _ _ _ x.2 (hφp x) (hφs x) y.1.2).1 ?_
      rw [mem_colSupport, h]
      exact mem_colSupport.1 (hφs y)
    have hyx : ReflTransGen B.Adj y.1.2 x.1.2 := by
      refine (hkey _ _ _ y.2 (hφp y) (hφs y) x.1.2).1 ?_
      rw [mem_colSupport, ← h]
      exact mem_colSupport.1 (hφs x)
    exact Subtype.ext ((M.subset_of_reflTransGen hBle hxy).antisymm
      (M.subset_of_reflTransGen hBle hyx))
  refine ⟨hB, ?_, ?_⟩
  · -- `φ` is injective
    have hφ : Function.Injective φ := by
      intro x y hxy
      have h1 : x.1.1 = y.1.1 := by rw [← hφp x, ← hφp y, hxy]
      have h2 : x.1.2 = y.1.2 := hvert x y fun k => by rw [hxy]
      exact Subtype.ext (Prod.ext h1 h2)
    simpa [Fintype.card_coe] using Fintype.card_le_of_injective φ hφ
  · -- an injection of `I(B)` into the set of rows of `M'`
    have hI : ∀ v : M.irreducibleVertices B, ∃ x : M.uncoveredPairs B, x.1.2 = v.1 := by
      rintro ⟨v, hv⟩
      obtain ⟨r, hr, hunc⟩ := (M.mem_irreducibleVertices).1 hv
      exact ⟨⟨(r, v), (M.mem_uncoveredPairs).2 ⟨hr, hunc⟩⟩, rfl⟩
    choose σ hσ using hI
    let ψ : M.irreducibleVertices B → univ.image fun i' => M' i' := fun v =>
      ⟨M' (φ (σ v)), mem_image_of_mem (fun i' => M' i') (mem_univ _)⟩
    have hψ : Function.Injective ψ := by
      intro v w hvw
      have h : M' (φ (σ v)) = M' (φ (σ w)) := congrArg Subtype.val hvw
      exact Subtype.ext ((hσ v).symm.trans ((hvert (σ v) (σ w) fun k => congrFun h (c k)).trans
        (hσ w)))
    have hcard := Fintype.card_le_of_injective ψ hψ
    rwa [Fintype.card_coe, Fintype.card_coe] at hcard

-- The source's Theorem 2.1, second part, for rows indexed by any finite type: every
-- conflict-free row split `M'` of `M` gives a branching `B` of `D_M` with `|U(B)|` at most the
-- number of rows of `M'` and `|I(B)|` at most its number of distinct rows. The branching is the
-- source's (Lemma 2.3): one column of `M` is chosen for each vertex `v` of `D_M`, with support
-- `s v` in `M'`, and `B` has the arcs `u → v` with `s u` nonempty and `s u ⊂ s v` with no
-- `s w` strictly between them.
theorem exists_isBranching_of_isRowSplit [Fintype ι'] {M' : Matrix ι' κ Bool} {p : ι' → ι}
    (hs : M'.IsRowSplit M p) (hcf : M'.IsConflictFree) :
    ∃ B, M.containmentDigraph.IsBranching B ∧ #(M.uncoveredPairs B) ≤ Fintype.card ι' ∧
      #(M.irreducibleVertices B) ≤ M'.numDistinctRows := by
  choose c hc using fun v : M.colSupports => mem_colSupports.1 v.2
  exact ⟨_, M.isBranching_of_isRowSplit_of_cols hs hcf c hc
    { Adj := fun u v => (M'.colSupport (c u)).Nonempty ∧
        M'.colSupport (c u) ⊂ M'.colSupport (c v) ∧
        ∀ w, ¬ (M'.colSupport (c u) ⊂ M'.colSupport (c w) ∧
          M'.colSupport (c w) ⊂ M'.colSupport (c v)) } fun _ _ => Iff.rfl⟩

-- `β(M)` is at most `|U(B)|` for every branching `B` of `D_M`.
theorem minUncoveredPairs_le {B : Digraph M.colSupports}
    (hB : M.containmentDigraph.IsBranching B) : M.minUncoveredPairs ≤ #(M.uncoveredPairs B) :=
  Nat.sInf_le ⟨B, hB, rfl⟩

-- `ζ(M)` is at most `|I(B)|` for every branching `B` of `D_M`.
theorem minIrreducibleVertices_le {B : Digraph M.colSupports}
    (hB : M.containmentDigraph.IsBranching B) :
    M.minIrreducibleVertices ≤ #(M.irreducibleVertices B) :=
  Nat.sInf_le ⟨B, hB, rfl⟩

-- `β(M)` is attained.
theorem exists_minUncoveredPairs :
    ∃ B, M.containmentDigraph.IsBranching B ∧ #(M.uncoveredPairs B) = M.minUncoveredPairs :=
  Nat.sInf_mem (s := {u | ∃ B, M.containmentDigraph.IsBranching B ∧ #(M.uncoveredPairs B) = u})
    ⟨_, ⊥, Digraph.isBranching_bot _, rfl⟩

-- `ζ(M)` is attained.
theorem exists_minIrreducibleVertices :
    ∃ B, M.containmentDigraph.IsBranching B ∧
      #(M.irreducibleVertices B) = M.minIrreducibleVertices :=
  Nat.sInf_mem
    (s := {z | ∃ B, M.containmentDigraph.IsBranching B ∧ #(M.irreducibleVertices B) = z})
    ⟨_, ⊥, Digraph.isBranching_bot _, rfl⟩

omit [Fintype ι] [DecidableEq ι] [Fintype κ] in
-- `γ(M)` is attained when `M` has finitely many rows and columns.
theorem exists_minConflictFreeSplitRows [Finite ι] [Finite κ] :
    ∃ (M' : Matrix (Fin M.minConflictFreeSplitRows) κ Bool)
      (p : Fin M.minConflictFreeSplitRows → ι), M'.IsRowSplit M p ∧ M'.IsConflictFree := by
  classical
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  obtain ⟨M', p, hs, hcf, -⟩ := M.exists_rowSplit_of_isBranching (Digraph.isBranching_bot _)
  exact Nat.sInf_mem (s := {m' | ∃ (M' : Matrix (Fin m') κ Bool) (p : Fin m' → ι),
    M'.IsRowSplit M p ∧ M'.IsConflictFree}) ⟨_, M', p, hs, hcf⟩

omit [Fintype ι] [DecidableEq ι] in
-- `η(M)` is attained when `M` has finitely many rows (and columns).
theorem exists_minConflictFreeSplitDistinctRows [Finite ι] :
    ∃ (m' : ℕ) (M' : Matrix (Fin m') κ Bool) (p : Fin m' → ι), M'.IsRowSplit M p ∧
      M'.IsConflictFree ∧ M'.numDistinctRows = M.minConflictFreeSplitDistinctRows := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨M', p, hs, hcf, -⟩ := M.exists_rowSplit_of_isBranching (Digraph.isBranching_bot _)
  exact Nat.sInf_mem (s := {d | ∃ (m' : ℕ) (M' : Matrix (Fin m') κ Bool) (p : Fin m' → ι),
    M'.IsRowSplit M p ∧ M'.IsConflictFree ∧ M'.numDistinctRows = d}) ⟨_, _, M', p, hs, hcf, rfl⟩

/-- **Conflict-free row splits are minimum uncovering branchings** (Hujdurović, Husić, Milanič,
Rizzi and Tomescu 2018, Theorem 2.1, without its running times). Let `M` be a binary matrix with
finitely many rows and columns, `D_M` its containment digraph, and, for a branching `B` of `D_M`,
`U(B)` its set of `B`-uncovered pairs and `I(B)` its set of `B`-irreducible vertices.

1. Every branching `B` of `D_M` gives a conflict-free row split `M'` of `M` with exactly `|U(B)|`
   rows and exactly `|I(B)|` distinct rows.
2. Every conflict-free row split `M'` of `M` with `m'` rows gives a branching `B` of `D_M` with
   `|U(B)| ≤ m'` and `|I(B)|` at most the number of distinct rows of `M'`.
3. Consequently `γ(M) = β(M)` and `η(M) = ζ(M)`: the least number of rows of a conflict-free row
   split of `M` equals the least `|U(B)|` over the branchings `B` of `D_M`, and the least number
   of distinct rows of a conflict-free row split of `M` equals the least `|I(B)|`. -/
theorem conflictFreeRowSplit_branching_correspondence :
    (∀ B, M.containmentDigraph.IsBranching B →
      ∃ (M' : Matrix (Fin #(M.uncoveredPairs B)) κ Bool) (p : Fin #(M.uncoveredPairs B) → ι),
        M'.IsRowSplit M p ∧ M'.IsConflictFree ∧
          M'.numDistinctRows = #(M.irreducibleVertices B)) ∧
    (∀ (m' : ℕ) (M' : Matrix (Fin m') κ Bool) (p : Fin m' → ι), M'.IsRowSplit M p →
      M'.IsConflictFree → ∃ B, M.containmentDigraph.IsBranching B ∧
        #(M.uncoveredPairs B) ≤ m' ∧ #(M.irreducibleVertices B) ≤ M'.numDistinctRows) ∧
    M.minConflictFreeSplitRows = M.minUncoveredPairs ∧
    M.minConflictFreeSplitDistinctRows = M.minIrreducibleVertices := by
  have part₂ : ∀ (m' : ℕ) (M' : Matrix (Fin m') κ Bool) (p : Fin m' → ι), M'.IsRowSplit M p →
      M'.IsConflictFree → ∃ B, M.containmentDigraph.IsBranching B ∧
        #(M.uncoveredPairs B) ≤ m' ∧ #(M.irreducibleVertices B) ≤ M'.numDistinctRows := by
    intro m' M' p hs hcf
    simpa using M.exists_isBranching_of_isRowSplit hs hcf
  refine ⟨fun B hB => M.exists_rowSplit_of_isBranching hB, part₂, ?_, ?_⟩
  · apply le_antisymm
    · obtain ⟨B, hB, hBu⟩ := M.exists_minUncoveredPairs
      obtain ⟨M', p, hs, hcf, -⟩ := M.exists_rowSplit_of_isBranching hB
      rw [← hBu]
      exact minConflictFreeSplitRows_le hs hcf
    · obtain ⟨M', p, hs, hcf⟩ := M.exists_minConflictFreeSplitRows
      obtain ⟨B, hB, hU, -⟩ := part₂ _ M' p hs hcf
      exact (M.minUncoveredPairs_le hB).trans hU
  · apply le_antisymm
    · obtain ⟨B, hB, hBi⟩ := M.exists_minIrreducibleVertices
      obtain ⟨M', p, hs, hcf, hd⟩ := M.exists_rowSplit_of_isBranching hB
      rw [← hBi, ← hd]
      exact minConflictFreeSplitDistinctRows_le hs hcf
    · obtain ⟨m', M', p, hs, hcf, hd⟩ := M.exists_minConflictFreeSplitDistinctRows
      obtain ⟨B, hB, -, hI⟩ := part₂ _ M' p hs hcf
      exact (M.minIrreducibleVertices_le hB).trans (hI.trans hd.le)

end Branching

end Matrix

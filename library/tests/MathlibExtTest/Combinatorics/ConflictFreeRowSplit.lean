/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.ConflictFreeRowSplit
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

/-!
# Tests for conflict-free row splits and minimum uncovering branchings

The examples compute conflicts, row splits and their numbers of distinct rows, the containment
digraph, the sets `U(B)` and `I(B)`, and the `B`-split on small matrices: the `3 × 2` conflict
pattern itself, for which every branching is empty and `γ = β = 4`, `η = ζ = 2`; and the running
example of Hujdurović, Husić, Milanič, Rizzi and Tomescu (2018, Figures 2-4), with its two
branchings `B₁` (`|U(B₁)| = 6`, `|I(B₁)| = 5`) and `B₂` (`|U(B₂)| = 7`, `|I(B₂)| = 4`). They also
give non-vacuity witnesses for the hypotheses of the main theorem.
-/

@[expose] public section

open Finset Matrix Relation

namespace MathlibExtTest.Combinatorics.ConflictFreeRowSplit

/-! ### The conflict pattern -/

/-- The `3 × 2` conflict pattern `((1, 1), (1, 0), (0, 1))`. -/
def pat : Matrix (Fin 3) (Fin 2) Bool :=
  !![true, true; true, false; false, true]

/-- Its two columns are in conflict (positive instance), so it is not conflict-free. -/
example : pat.InConflict 0 1 := ⟨0, 1, 2, rfl, rfl, rfl, rfl, rfl, rfl⟩

example : ¬ pat.IsConflictFree := fun h => h 0 1 ⟨0, 1, 2, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- No column of `pat` is in conflict with itself (negative instance). -/
example (j : Fin 2) : ¬ pat.InConflict j j := by
  rintro ⟨r, r', r'', -, -, h₃, h₄, -, -⟩
  rw [h₃] at h₄
  exact Bool.noConfusion h₄

/-- Nested supports `{0, 1} ⊆ {0, 1, 2}` and a disjoint one `{3}`: conflict-free. -/
def lam : Matrix (Fin 4) (Fin 3) Bool :=
  !![true, true, false; true, true, false; false, true, false; false, false, true]

example : lam.IsConflictFree := by
  unfold IsConflictFree InConflict
  decide

/-- The characterization by supports, on both matrices. -/
example : pat.colSupport 0 = {0, 1} ∧ pat.colSupport 1 = {0, 2} := by decide

example : ¬ (pat.colSupport 0 ⊆ pat.colSupport 1 ∨ pat.colSupport 1 ⊆ pat.colSupport 0 ∨
    Disjoint (pat.colSupport 0) (pat.colSupport 1)) := by
  decide

example : lam.IsConflictFree ↔ ∀ j j', lam.colSupport j ⊆ lam.colSupport j' ∨
    lam.colSupport j' ⊆ lam.colSupport j ∨ Disjoint (lam.colSupport j) (lam.colSupport j') :=
  isConflictFree_iff_laminar

/-- A conflict-free row split of the pattern: row `0 = (1, 1)` is split into `(1, 0)` and
`(0, 1)`; rows `1` and `2` are kept. -/
def patSplit : Matrix (Fin 4) (Fin 2) Bool :=
  !![true, false; false, true; true, false; false, true]

/-- Which row of the pattern each row of the split comes from. -/
def patOwner : Fin 4 → Fin 3 := ![0, 0, 1, 2]

theorem patSplit_isRowSplit : patSplit.IsRowSplit pat patOwner := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

theorem patSplit_isConflictFree : patSplit.IsConflictFree := by
  unfold IsConflictFree InConflict
  decide

/-- The same split in the source's words: each row of the pattern is the bitwise OR of its split
rows. -/
example : ∀ i, pat i = ({i' | patOwner i' = i} : Finset (Fin 4)).sup fun i' => patSplit i' :=
  isRowSplit_iff_eq_sup.1 patSplit_isRowSplit

/-- The split has four rows but only two distinct ones. -/
example : patSplit.numDistinctRows = 2 := by decide

/-- Dropping the split row `(1, 0)` of row `0` loses its first entry: not a row split
(negative instance). -/
example : ¬ (patSplit.submatrix ![1, 2, 3] id).IsRowSplit pat ![0, 1, 2] := by
  intro h
  exact absurd (h 0 0) (by decide)

/-- The pattern is a row split of itself, each row its own split row, but not a conflict-free
one. -/
example : pat.IsRowSplit pat id ∧ ¬ pat.IsConflictFree :=
  ⟨fun i j => by fin_cases i <;> fin_cases j <;> decide,
    fun h => h 0 1 ⟨0, 1, 2, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-! ### The containment digraph of the pattern has no arcs -/

theorem pat_not_adj (u v : pat.colSupports) : ¬ pat.containmentDigraph.Adj u v := by
  revert u v
  decide

/-- Every branching of `D_pat` has no arcs, so `U(B)` and `I(B)` are those of `⊥`. -/
theorem pat_uncoveredPairs {B : Digraph pat.colSupports}
    (hB : pat.containmentDigraph.IsBranching B) :
    pat.uncoveredPairs B = pat.uncoveredPairs ⊥ ∧
      pat.irreducibleVertices B = pat.irreducibleVertices ⊥ := by
  have hB' : ∀ u v, ¬ B.Adj u v := fun u v h => pat_not_adj u v (hB.le h)
  constructor
  · ext x
    simp [mem_uncoveredPairs, hB']
  · ext v
    simp [mem_irreducibleVertices, hB']

theorem pat_card_uncoveredPairs_bot : #(pat.uncoveredPairs ⊥) = 4 := by
  rw [uncoveredPairs_eq_filter]
  decide

theorem pat_card_irreducibleVertices_bot : #(pat.irreducibleVertices ⊥) = 2 := by
  rw [irreducibleVertices_eq_filter]
  decide

/-- `β = 4` for the pattern. -/
theorem pat_minUncoveredPairs : pat.minUncoveredPairs = 4 := by
  obtain ⟨B, hB, hBu⟩ := pat.exists_minUncoveredPairs
  rw [← hBu, (pat_uncoveredPairs hB).1, pat_card_uncoveredPairs_bot]

/-- `ζ = 2` for the pattern. -/
theorem pat_minIrreducibleVertices : pat.minIrreducibleVertices = 2 := by
  obtain ⟨B, hB, hBi⟩ := pat.exists_minIrreducibleVertices
  rw [← hBi, (pat_uncoveredPairs hB).2, pat_card_irreducibleVertices_bot]

/-- Hence, by the main theorem, `γ = 4` and `η = 2`: `patSplit` is an optimal split for both
problems. -/
example : pat.minConflictFreeSplitRows = 4 ∧ pat.minConflictFreeSplitDistinctRows = 2 := by
  obtain ⟨-, -, hγ, hη⟩ := pat.conflictFreeRowSplit_branching_correspondence
  exact ⟨hγ.trans pat_minUncoveredPairs, hη.trans pat_minIrreducibleVertices⟩

/-! ### The running example of the source (Figures 2-4) -/

/-- The source's matrix `M`, rows `r₁, …, r₄` and columns `c₁, …, c₆` numbered from `0`. -/
def ex : Matrix (Fin 4) (Fin 6) Bool :=
  !![true, false, true, true, true, true;
     false, false, false, true, true, false;
     false, true, true, false, true, true;
     false, false, false, false, false, true]

/-- Its column supports are the source's `v₁ = {r₁}`, `v₂ = {r₃}`, `v₃ = {r₁, r₃}`,
`v₄ = {r₁, r₂}`, `v₅ = {r₁, r₂, r₃}` and `v₆ = {r₁, r₃, r₄}`. -/
example : ex.colSupports = {{0}, {2}, {0, 2}, {0, 1}, {0, 1, 2}, {0, 2, 3}} := by decide

/-- The vertices `v₁ = {r₁}`, `v₃ = {r₁, r₃}` and `v₆ = {r₁, r₃, r₄}` of `D_ex`. -/
def v₁ : ex.colSupports := ⟨{0}, by decide⟩

def v₃ : ex.colSupports := ⟨{0, 2}, by decide⟩

def v₆ : ex.colSupports := ⟨{0, 2, 3}, by decide⟩

/-- The arcs of the branching `B₁` of the source's Figure 3, which the source gives as optimal for
the number of rows. -/
def arcs₁ : Finset (Finset (Fin 4) × Finset (Fin 4)) :=
  {({0}, {0, 2}), ({2}, {0, 2}), ({0, 2}, {0, 2, 3}), ({0, 1}, {0, 1, 2})}

/-- The arcs of the branching `B₂` of the source's Figure 3, which the source gives as optimal for
the number of distinct rows. -/
def arcs₂ : Finset (Finset (Fin 4) × Finset (Fin 4)) :=
  {({0}, {0, 2}), ({2}, {0, 2}), ({0, 2}, {0, 1, 2}), ({0, 1}, {0, 1, 2})}

/-- The digraph on the vertices of `D_ex` with the given arcs. -/
def ofArcs (A : Finset (Finset (Fin 4) × Finset (Fin 4))) : Digraph ex.colSupports where
  Adj u v := ((u : Finset (Fin 4)), (v : Finset (Fin 4))) ∈ A

instance (A : Finset (Finset (Fin 4) × Finset (Fin 4))) : DecidableRel (ofArcs A).Adj :=
  fun u v => inferInstanceAs (Decidable (((u : Finset (Fin 4)), (v : Finset (Fin 4))) ∈ A))

/-- `B₁` and `B₂` are branchings of `D_ex` (non-vacuity of the first part of the theorem with
arcs). -/
theorem isBranching_ofArcs₁ : ex.containmentDigraph.IsBranching (ofArcs arcs₁) := by
  refine ⟨fun u v h => ?_, fun u v w h₁ h₂ => ?_⟩
  · revert u v
    decide
  · revert u v w
    decide

theorem isBranching_ofArcs₂ : ex.containmentDigraph.IsBranching (ofArcs arcs₂) := by
  refine ⟨fun u v h => ?_, fun u v w h₁ h₂ => ?_⟩
  · revert u v
    decide
  · revert u v w
    decide

/-- A set of arcs with two arcs leaving `v₁` is not a branching (negative instance). -/
example : ¬ ex.containmentDigraph.IsBranching (ofArcs {({0}, {0, 2}), ({0}, {0, 1})}) := by
  intro h
  have := h.2 (u := ⟨{0}, by decide⟩) (v := ⟨{0, 2}, by decide⟩) (w := ⟨{0, 1}, by decide⟩)
    (by decide) (by decide)
  exact absurd (congrArg Subtype.val this) (by decide)

/-- An arc `v₃ → v₁` reverses an inclusion: not a subdigraph of `D_ex` (negative instance). -/
example : ¬ ex.containmentDigraph.IsBranching (ofArcs {({0, 2}, {0})}) := by
  intro h
  exact absurd (h.le (v := ⟨{0, 2}, by decide⟩) (w := ⟨{0}, by decide⟩) (by decide))
    (by decide)

/-- `|U(B₁)| = 6`, `|I(B₁)| = 5`, `|U(B₂)| = 7` and `|I(B₂)| = 4`, as in the source's Figure 3. -/
example : #(ex.uncoveredPairs (ofArcs arcs₁)) = 6 := by
  rw [uncoveredPairs_eq_filter]
  decide

example : #(ex.irreducibleVertices (ofArcs arcs₁)) = 5 := by
  rw [irreducibleVertices_eq_filter]
  decide

example : #(ex.uncoveredPairs (ofArcs arcs₂)) = 7 := by
  rw [uncoveredPairs_eq_filter]
  decide

example : #(ex.irreducibleVertices (ofArcs arcs₂)) = 4 := by
  rw [irreducibleVertices_eq_filter]
  decide

/-- The pair `(r₄, v₆)` is `B₁`-uncovered: `r₄` lies in no in-neighbour of `v₆`... -/
example : ((3 : Fin 4), v₆) ∈ ex.uncoveredPairs (ofArcs arcs₁) := by
  rw [uncoveredPairs_eq_filter]
  decide

/-- ...while `r₁` is covered in `v₃`, through the arc `v₁ → v₃` of `B₁`. -/
example : ((0 : Fin 4), v₃) ∉ ex.uncoveredPairs (ofArcs arcs₁) := by
  rw [uncoveredPairs_eq_filter]
  decide

/-- The pair `(r₁, v₁)` is `B₁`-uncovered. -/
theorem mem₁ : ((0 : Fin 4), v₁) ∈ ex.uncoveredPairs (ofArcs arcs₁) := by
  rw [uncoveredPairs_eq_filter]
  decide

/-- Entries of the `B₁`-split: the row of `(r₁, v₁)` has `1` in the columns `c₁`, `c₃`, `c₆` of
the supports `v₁ → v₃ → v₆` reachable from `v₁`, and `0` in the column `c₂` of `v₂ = {r₃}`. -/
example : ex.branchingSplit (ofArcs arcs₁) ⟨_, mem₁⟩ 5 = true := by
  rw [branchingSplit_apply]
  have h₁ : (ofArcs arcs₁).Adj v₁ v₃ := by decide
  have h₂ : (ofArcs arcs₁).Adj v₃ ⟨ex.colSupport 5, ex.colSupport_mem_colSupports 5⟩ := by
    decide
  exact (ReflTransGen.single h₁).tail h₂

example : ex.branchingSplit (ofArcs arcs₁) ⟨_, mem₁⟩ 0 = true ∧
    ex.branchingSplit (ofArcs arcs₁) ⟨_, mem₁⟩ 2 = true := by
  rw [branchingSplit_apply, branchingSplit_apply]
  have h₀ : (⟨ex.colSupport 0, ex.colSupport_mem_colSupports 0⟩ : ex.colSupports) = v₁ := by
    decide
  have h₁ : (ofArcs arcs₁).Adj v₁ ⟨ex.colSupport 2, ex.colSupport_mem_colSupports 2⟩ := by
    decide
  refine ⟨?_, ReflTransGen.single h₁⟩
  rw [h₀]

example : ex.branchingSplit (ofArcs arcs₁) ⟨_, mem₁⟩ 1 = false := by
  rw [← Bool.not_eq_true, branchingSplit_apply]
  intro h
  have := ex.subset_of_reflTransGen isBranching_ofArcs₁.le h
  exact absurd this (by decide)

/-- The `B₁`-split is a conflict-free row split of `ex` with `5` distinct rows (its rows are the
`6` pairs of `U(B₁)`), and the `B₂`-split one with `4` distinct rows (its rows are the `7` pairs
of `U(B₂)`): the first part of the theorem, as in the source's Figure 3. -/
example : (ex.branchingSplit (ofArcs arcs₁)).IsRowSplit ex (fun x => x.1.1) ∧
    (ex.branchingSplit (ofArcs arcs₁)).IsConflictFree ∧
    (ex.branchingSplit (ofArcs arcs₁)).numDistinctRows = 5 := by
  refine ⟨ex.branchingSplit_isRowSplit isBranching_ofArcs₁.le,
    ex.branchingSplit_isConflictFree isBranching_ofArcs₁.rightUnique, ?_⟩
  rw [ex.numDistinctRows_branchingSplit isBranching_ofArcs₁.le, irreducibleVertices_eq_filter]
  decide

example : (ex.branchingSplit (ofArcs arcs₂)).IsRowSplit ex (fun x => x.1.1) ∧
    (ex.branchingSplit (ofArcs arcs₂)).IsConflictFree ∧
    (ex.branchingSplit (ofArcs arcs₂)).numDistinctRows = 4 := by
  refine ⟨ex.branchingSplit_isRowSplit isBranching_ofArcs₂.le,
    ex.branchingSplit_isConflictFree isBranching_ofArcs₂.rightUnique, ?_⟩
  rw [ex.numDistinctRows_branchingSplit isBranching_ofArcs₂.le, irreducibleVertices_eq_filter]
  decide

/-- So `γ(ex) ≤ 6` and `η(ex) ≤ 4`, the values the source's Figure 3 gives as the optima. -/
example : ex.minConflictFreeSplitRows ≤ 6 ∧ ex.minConflictFreeSplitDistinctRows ≤ 4 := by
  obtain ⟨-, -, hγ, hη⟩ := ex.conflictFreeRowSplit_branching_correspondence
  refine ⟨hγ ▸ (ex.minUncoveredPairs_le isBranching_ofArcs₁).trans_eq ?_,
    hη ▸ (ex.minIrreducibleVertices_le isBranching_ofArcs₂).trans_eq ?_⟩
  · rw [uncoveredPairs_eq_filter]
    decide
  · rw [irreducibleVertices_eq_filter]
    decide

/-! ### Non-vacuity of the hypotheses of the main theorem -/

/-- Every binary matrix with finitely many rows and columns has a branching (the empty one) and
a conflict-free row split (its `⊥`-split), so neither hypothesis bundle of the main theorem is
vacuous. -/
example {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] (M : Matrix ι κ Bool) :
    M.containmentDigraph.IsBranching ⊥ ∧
      ∃ (m' : ℕ) (M' : Matrix (Fin m') κ Bool) (p : Fin m' → ι),
        M'.IsRowSplit M p ∧ M'.IsConflictFree := by
  refine ⟨Digraph.isBranching_bot _, ?_⟩
  obtain ⟨M', p, hs, hcf, -⟩ := M.exists_rowSplit_of_isBranching (Digraph.isBranching_bot _)
  exact ⟨_, M', p, hs, hcf⟩

/-- The second part of the theorem applied to `patSplit`: a branching with `|U(B)| ≤ 4` and
`|I(B)| ≤ 2`. -/
example : ∃ B, pat.containmentDigraph.IsBranching B ∧ #(pat.uncoveredPairs B) ≤ 4 ∧
    #(pat.irreducibleVertices B) ≤ patSplit.numDistinctRows :=
  pat.conflictFreeRowSplit_branching_correspondence.2.1 4 patSplit patOwner patSplit_isRowSplit
    patSplit_isConflictFree

/-- The branching of the source's Lemma 2.3 for `patSplit`, for any choice of one column of each
vertex: it has `|U(B)| ≤ 4` and `|I(B)| ≤ 2`. -/
example (c : pat.colSupports → Fin 2) (hc : ∀ v, pat.colSupport (c v) = v) :
    let B : Digraph pat.colSupports :=
      { Adj := fun u v => (patSplit.colSupport (c u)).Nonempty ∧
          patSplit.colSupport (c u) ⊂ patSplit.colSupport (c v) ∧
          ∀ w, ¬ (patSplit.colSupport (c u) ⊂ patSplit.colSupport (c w) ∧
            patSplit.colSupport (c w) ⊂ patSplit.colSupport (c v)) }
    pat.containmentDigraph.IsBranching B ∧ #(pat.uncoveredPairs B) ≤ 4 ∧
      #(pat.irreducibleVertices B) ≤ patSplit.numDistinctRows := by
  intro B
  simpa using pat.isBranching_of_isRowSplit_of_cols patSplit_isRowSplit patSplit_isConflictFree
    c hc B fun _ _ => Iff.rfl

end MathlibExtTest.Combinatorics.ConflictFreeRowSplit

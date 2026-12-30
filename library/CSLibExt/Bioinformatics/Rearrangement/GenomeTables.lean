/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DCJMedianDefs

/-!
# Genome tables indexed by gene extremity

Two tables store a genome on `N` genes: one lists its adjacencies and telomeres, one column each,
and the other gives, for each gene, the columns that hold its tail and its head. Genomes are those
of `MetaMathlibExt.Complexity.NPComplete.DCJMedian.IsGenome` on the extremities `Fin (2 * N)`,
where gene `g` has tail `2g` and head `2g + 1`.

Every genome has such tables, each extremity lies in exactly one column, and there are at most
`2N` columns.
-/

@[expose] public section

namespace Cslib.Bioinformatics.Rearrangement

open MetaMathlibExt.Complexity.NPComplete.DCJMedian

variable {N : ℕ}

/-- The tail `2g` (`head = false`) or the head `2g + 1` (`head = true`) of gene `g`. -/
def GenomeTables.extremity (g : Fin N) (head : Bool) : Fin (2 * N) :=
  ⟨2 * g + head.toNat, by have := head.toNat_le; omega⟩

/-- **Two-table representation of a genome.** Let $G$ be a genome on $N$ genes: a simple graph on
the $2N$ extremities in which each extremity has at most one neighbour. Its elements are its
adjacencies (the edges, unordered pairs of extremities) and its telomeres (the extremities with no
neighbour). A two-table representation of $G$ consists of:

- a table with two rows and one column per element of $G$. An adjacency occupies both cells of its
  column, in either order; a telomere occupies the first cell, and the second is marked empty
  (`none`);
- an index with one column per gene and one row each for tail and head, whose entry is the column
  of the first table that contains the corresponding extremity.

The first table has at most $2N$ columns (`GenomeTables.width_le`), so both tables have no column
when $N = 0$.

Source: A. Bergeron, J. Mixtacki and J. Stoye, A Unifying View of Genome Rearrangements,
WABI 2006, LNBI 4175, §3 (pp. 165–166) and §4 (pp. 168–169, Tables 1 and 2). -/
structure GenomeTables (G : SimpleGraph (Fin (2 * N))) where
  /-- The graph is a genome. -/
  isGenome : IsGenome G
  /-- The number of columns of the first table. -/
  width : ℕ
  /-- The first row, which is always filled. -/
  first : Fin width → Fin (2 * N)
  /-- The second row, where `none` marks an empty cell. -/
  second : Fin width → Option (Fin (2 * N))
  /-- A column with two filled cells holds an adjacency. -/
  adj_of_second_eq_some : ∀ c y, second c = some y → G.Adj (first c) y
  /-- A column with an empty cell holds a telomere. -/
  not_adj_of_second_eq_none : ∀ c, second c = none → ∀ y, ¬ G.Adj (first c) y
  /-- Each adjacency has exactly one column, which holds its extremities in either order. -/
  existsUnique_of_adj : ∀ x y, G.Adj x y →
    ∃! c, first c = x ∧ second c = some y ∨ first c = y ∧ second c = some x
  /-- Each telomere has exactly one column. -/
  existsUnique_of_not_adj : ∀ x, (∀ y, ¬ G.Adj x y) → ∃! c, first c = x ∧ second c = none
  /-- The index: the column for the tail (`false`) or the head (`true`) of each gene. -/
  index : Fin N → Bool → Fin width
  /-- The indexed column contains the extremity. -/
  index_spec : ∀ g head, first (index g head) = GenomeTables.extremity g head ∨
    second (index g head) = some (GenomeTables.extremity g head)

namespace GenomeTables

variable {G : SimpleGraph (Fin (2 * N))}

/-- **One column per extremity.** In the first table of a two-table representation of a genome,
each extremity lies in exactly one column. So the condition on the index determines it. -/
theorem existsUnique_column (T : GenomeTables G) (v : Fin (2 * N)) :
    ∃! c, T.first c = v ∨ T.second c = some v := by
  by_cases h : ∃ w, G.Adj v w
  · obtain ⟨w, hw⟩ := h
    obtain ⟨c, hc, huniq⟩ := T.existsUnique_of_adj v w hw
    refine ⟨c, hc.imp And.left And.right, fun d hd => huniq d ?_⟩
    rcases hd with hd | hd
    · left
      cases hs : T.second d with
      | none => exact absurd (hd ▸ hw) (T.not_adj_of_second_eq_none d hs w)
      | some y => exact ⟨hd, congrArg some
          (T.isGenome v _ _ (hd ▸ T.adj_of_second_eq_some d y hs) hw)⟩
    · exact .inr ⟨T.isGenome v _ _ (T.adj_of_second_eq_some d v hd).symm hw, hd⟩
  · push Not at h
    obtain ⟨c, hc, huniq⟩ := T.existsUnique_of_not_adj v h
    refine ⟨c, .inl hc.1, fun d hd => huniq d ?_⟩
    rcases hd with hd | hd
    · refine ⟨hd, Option.eq_none_iff_forall_ne_some.2 fun y hy => h y ?_⟩
      exact hd ▸ T.adj_of_second_eq_some d y hy
    · exact absurd (T.adj_of_second_eq_some d v hd).symm (h _)

/-- **Number of columns.** The first table of a two-table representation of a genome on $N$ genes
has at most $2N$ columns. -/
theorem width_le (T : GenomeTables G) : T.width ≤ 2 * N := by
  have h : Function.Injective T.first := fun c d hcd =>
    (T.existsUnique_column (T.first c)).unique (.inl rfl) (.inl hcd.symm)
  simpa using Fintype.card_le_of_injective _ h

/-- **Existence.** Every genome has a two-table representation. -/
theorem nonempty (hG : IsGenome G) : Nonempty (GenomeTables G) := by
  classical
  -- One column for each telomere, and one for the smaller extremity of each adjacency.
  let S := {v : Fin (2 * N) // ∀ w, G.Adj v w → v < w}
  let e : Fin (Fintype.card S) ≃ S := (Fintype.equivFin S).symm
  let first (c : Fin (Fintype.card S)) : Fin (2 * N) := (e c).1
  let second (c : Fin (Fintype.card S)) : Option (Fin (2 * N)) :=
    if h : ∃ w, G.Adj (first c) w then some h.choose else none
  have hsome {c y} : second c = some y ↔ G.Adj (first c) y := by
    by_cases h : ∃ w, G.Adj (first c) w
    · simp only [second, dite_eq_left h, Option.some.injEq]
      exact ⟨fun hy => hy ▸ h.choose_spec, fun hy => hG _ _ _ h.choose_spec hy⟩
    · simp only [second, dite_eq_right h, reduceCtorEq, false_iff]
      exact fun hy => h ⟨y, hy⟩
  have hnone {c} : second c = none ↔ ∀ y, ¬ G.Adj (first c) y := by
    simp only [Option.eq_none_iff_forall_ne_some, ne_eq, hsome]
  have hfirst (v : S) : first (e.symm v) = v := by simp [first]
  have hinj : Function.Injective first := Subtype.val_injective.comp e.injective
  have hcol (v : Fin (2 * N)) : ∃ c, first c = v ∨ second c = some v := by
    by_cases h : ∀ w, G.Adj v w → v < w
    · exact ⟨e.symm ⟨v, h⟩, .inl (hfirst _)⟩
    · push Not at h
      obtain ⟨w, hw, hle⟩ := h
      have hlt : w < v := lt_of_le_of_ne hle hw.ne'
      exact ⟨e.symm ⟨w, fun x hx => hG w _ _ hw.symm hx ▸ hlt⟩, .inr (hsome.2 (by
        rw [hfirst]; exact hw.symm))⟩
  refine ⟨{
    isGenome := hG
    width := Fintype.card S
    first := first
    second := second
    adj_of_second_eq_some := fun _ _ => hsome.1
    not_adj_of_second_eq_none := fun _ => hnone.1
    existsUnique_of_adj := fun x y hxy => ?_
    existsUnique_of_not_adj := fun x hx => ?_
    index := fun g b => (hcol (extremity g b)).choose
    index_spec := fun g b => (hcol (extremity g b)).choose_spec }⟩
  · have key {c d a b} (hab : G.Adj a b) (hc : first c = a ∧ second c = some b)
        (hd : first d = b ∧ second d = some a) : False := by
      have h₁ := (e c).2 b (by simpa [first, ← hc.1] using hab)
      have h₂ := (e d).2 a (by simpa [first, ← hd.1] using hab.symm)
      change first c < b at h₁
      change first d < a at h₂
      rw [hc.1] at h₁
      rw [hd.1] at h₂
      exact lt_asymm h₁ h₂
    have hex : ∃ c, first c = x ∧ second c = some y ∨ first c = y ∧ second c = some x := by
      obtain ⟨c, hc | hc⟩ := hcol x
      · exact ⟨c, .inl ⟨hc, hsome.2 (hc ▸ hxy)⟩⟩
      · exact ⟨c, .inr ⟨hG x _ _ (hsome.1 hc).symm hxy, hc⟩⟩
    obtain ⟨c, hc⟩ := hex
    refine ⟨c, hc, fun d hd => hinj ?_⟩
    rcases hc with hc | hc <;> rcases hd with hd | hd
    · rw [hd.1, hc.1]
    · exact (key hxy hc hd).elim
    · exact (key hxy hd hc).elim
    · rw [hd.1, hc.1]
  · refine ⟨e.symm ⟨x, fun w hw => (hx w hw).elim⟩, ⟨hfirst _, hnone.2 ?_⟩, fun d hd => hinj ?_⟩
    · rw [hfirst]; exact hx
    · rw [hfirst]; exact hd.1

end GenomeTables

end Cslib.Bioinformatics.Rearrangement

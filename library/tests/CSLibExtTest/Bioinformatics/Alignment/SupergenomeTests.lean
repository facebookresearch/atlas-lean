/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Bioinformatics.Alignment.Supergenome

/-!
# Positional supergenome examples

Two assemblies order their first contigs as `[2,0,3,4]` and `[0,2,3,4]`. Their second
contigs consist solely of blocks 1 and 5 respectively; their third contigs are empty.
Positions are distinguishable even if *every* letter is the same. The first assembly's
block 2 has a middle gap, whereas the second assembly occupies all three columns there.
-/

namespace Cslib.Bioinformatics.Alignment.Supergenome.Tests

private def widths (b : Fin 6) := if b = 2 then 3 else 1

private def blockId (other : Bool) (r : Fin 5) : Fin 6 :=
  if r = 0 then (if other then 0 else 2) else if r = 1 then (if other then 2 else 0)
  else if r = 2 then 3 else if r = 3 then 4 else if other then 5 else 1

private def occupied (other : Bool) (b : Fin 6) : Finset (Fin (widths b)) :=
  if h : b = 2 then
    if other then Finset.univ else {⟨0, by simp [widths, h]⟩, ⟨2, by simp [widths, h]⟩}
  else Finset.univ

private def rows (other : Bool) : Assembly widths where
  contigs := 3
  length c := if c = 0 then (if other then 6 else 5) else if c = 1 then 1 else 0
  rows := 5
  block := blockId other
  contig r := if r = 4 then 1 else 0
  start r := if r = 0 ∨ r = 4 then 0 else if r = 1 then (if other then 1 else 2)
    else if r = 2 then (if other then 4 else 3) else (if other then 5 else 4)
  reverse r := other || r == 0
  occupied r := occupied other (blockId other r)
  nonempty := by cases other <;> decide +kernel
  bounded := by cases other <;> decide +kernel

private instance {n : ℕ} {w : Fin n → ℕ} (A : Assembly w) (r c p) : Decidable (A.Covers r c p) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

private theorem valid (g : Bool) : (rows g).Valid := by
  let A := rows g
  have h : ∀ r s c (p : Fin (A.length c)), A.Covers r c p → A.Covers s c p →
      A.block r = A.block s := by cases g <;> decide +kernel
  refine ⟨?_, ?_, ?_⟩
  · unfold Assembly.Complete
    cases g <;> decide +kernel
  · intro r s c p hr hs
    have bd := A.bounded r
    rw [hr.1] at bd
    exact h r s c ⟨p,hr.2.2.trans_le bd⟩ hr hs
  · unfold Function.Injective
    cases g <;> decide +kernel

private def msa : MultipleAlignment 2 6 where
  width := widths
  assembly g := rows (g != 0)
  represented := by decide +kernel

private theorem msa_valid : msa.IsSupergenome := fun g ↦ valid (g != 0)

private instance {n : ℕ} {w : Fin n → ℕ} (A : Assembly w) (r s) : Decidable (A.Before r s) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

private instance {n : ℕ} {w : Fin n → ℕ} (A : Assembly w) (r s) : Decidable (A.Precedes r s) :=
  inferInstanceAs (Decidable (A.Before r s ∧ ¬ ∃ t, A.Before r t ∧ A.Before t s))

private instance {n : ℕ} {w : Fin n → ℕ} (A : Assembly w) (b d) : Decidable (A.Edge b d) :=
  inferInstanceAs (Decidable (∃ r s, A.block r = b ∧ A.block s = d ∧ A.Precedes r s))

/-- Independent, literal paths: check every ordered pair including loops and cross-contig edges. -/
private theorem edge_oracle (g : Bool) : ∀ b d, (rows g).Edge b d ↔
    (b,d) ∈ (if g then [(0,2),(2,3),(3,4)] else [(2,0),(0,3),(3,4)] : List (Fin 6 × Fin 6)) := by
  cases g <;> decide +kernel

/-- A shared arrow has two distinct color witnesses in the global quiver. -/
private theorem parallel_arrows : ∃ e f : msa.quiver.Hom 3 4, e ≠ f := by
  refine ⟨⟨0, by decide +kernel⟩, ⟨1, by decide +kernel⟩, ?_⟩
  exact fun h ↦ (by decide : (0 : Fin 2) ≠ 1) (congrArg Subtype.val h)

/-- Each assembly keeps its singleton but excludes the block on the other assembly's singleton. -/
private theorem vertex_oracle : ∀ (g : Bool) (b : Fin 6), b ∈ (rows g).Visited ↔
    b ≠ (if g then 1 else 5) := by
  change ∀ (g : Bool) (b : Fin 6), (∃ r, (rows g).block r = b) ↔ _
  decide +kernel

/-- Row counts, not edge endpoints, distinguish a singleton contig from an empty one. -/
private theorem path_sizes : ∀ (g : Bool) (c : Fin 3), ((rows g).starts c).card =
    (if c = 0 then 4 else if c = 1 then 1 else 0) := by decide +kernel

/-- At the isolated real visit the rank must be zero, because the contig has one row. -/
private theorem singleton_vertex :
    ((rows false).pathVertices (valid false) ⟨(1 : Fin 3), ⟨0, by decide⟩⟩).val = 1 := by
  let r : Fin (rows false).rows := ⟨4, by decide⟩
  let x := (rows false).rank r
  have bound : x.2.val < 1 := by exact x.2.isLt
  have eq : x = ⟨(1 : Fin 3), ⟨0, by decide⟩⟩ :=
    Sigma.ext (by rfl) (heq_of_eq (Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ bound))))
  exact (congrArg (fun y ↦ ((rows false).pathVertices (valid false) y).val) eq.symm).trans
    ((rows false).pathVertices_rank (valid false) r)

private def expected (g : Bool) (r : Fin 5) (i : Fin ((rows g).occupied r).card) :
    Fin (widths ((rows g).block r)) :=
  ⟨if !g && (rows g).block r == 2 then 2 * i.val else i.val, by
    have hb : ∀ (k : Bool) (s : Fin 5) (j : Fin ((rows k).occupied s).card),
        (if !k && (rows k).block s == 2 then 2 * j.val else j.val) < widths ((rows k).block s) := by
      decide +kernel
    exact hb g r i⟩

private theorem column_oracle (g : Bool) (r : Fin 5) (i : Fin ((rows g).occupied r).card) :
    (rows g).column r i = expected g r (if (rows g).reverse r then i.rev else i) := by
  have mem : ∀ (k : Bool) (s : Fin 5) j, expected k s j ∈ (rows k).occupied s := by decide +kernel
  have mono : ∀ (k : Bool) (s : Fin 5) i j, i < j → expected k s i < expected k s j := by
    decide +kernel
  have eq := Finset.orderEmbOfFin_unique rfl (mem g r) (fun i j h ↦ mono g r i j h)
  exact (congrFun eq _).symm

private theorem coordinate_oracle (g : Bool) (r : Fin 5) (i : Fin ((rows g).occupied r).card) :
    (rows g).coordinate (valid g) ((rows g).position r i) =
      ⟨(rows g).block r, expected g r (if (rows g).reverse r then i.rev else i)⟩ :=
  ((rows g).coordinate_position (valid g) r i).trans (congrArg (Sigma.mk _) (column_oracle g r i))

/-- For this all-one-letter example the reversed first interval has physical offsets 0,1 and
columns 2,0; column 1 is a gap. Test physical endpoints, not just the local gap map. -/
private theorem reverse_first :
    (rows false).coordinate (valid false) ⟨(0 : Fin 3), ⟨0, by decide⟩⟩ = ⟨2, ⟨2, by decide⟩⟩ := by
  exact coordinate_oracle false 0 ⟨0, by decide⟩

private theorem reverse_last :
    (rows false).coordinate (valid false) ⟨(0 : Fin 3), ⟨1, by decide⟩⟩ = ⟨2, ⟨0, by decide⟩⟩ := by
  exact coordinate_oracle false 0 ⟨1, by decide⟩

private theorem last_base :
    (rows false).coordinate (valid false) ⟨(0 : Fin 3), ⟨4, by decide⟩⟩ = ⟨4, ⟨0, by decide⟩⟩ := by
  exact coordinate_oracle false 3 ⟨0, by decide⟩

/-- The other assembly really can share the first assembly's block and column. -/
private theorem shared_coordinate :
    (rows true).coordinate (valid true) ⟨(0 : Fin 3), ⟨1, by decide⟩⟩ = ⟨2, ⟨2, by decide⟩⟩ := by
  exact coordinate_oracle true 1 ⟨0, by decide⟩

/-- Row enumeration is not contig order: row 0 is last, after rows 1 and 2. -/
private abbrev shuffled : Assembly (fun _ : Fin 3 ↦ 1) where
  contigs := 1
  length _ := 3
  rows := 3
  contig _ := 0
  block := id
  start r := if r = 0 then 2 else r.val - 1
  reverse _ := true
  occupied _ := Finset.univ
  nonempty _ := Finset.univ_nonempty
  bounded := by decide +kernel

private theorem shuffled_valid : shuffled.Valid := by
  constructor
  · unfold Assembly.Complete
    decide +kernel
  · intro r s c p hr hs
    have h : ∀ r s c (p : Fin 3), shuffled.Covers r c p → shuffled.Covers s c p → r = s := by
      decide +kernel
    have bound : p < 3 := hr.2.2.trans_le (shuffled.bounded r)
    exact h r s c ⟨p,bound⟩ hr hs
  · exact Function.injective_id

private theorem shuffled_rank : (shuffled.rank 0).2.val = 2 := by
  have a := ((shuffled.precedes_iff_rank shuffled_valid 1 2).1 (by decide +kernel)).2
  have b := ((shuffled.precedes_iff_rank shuffled_valid 2 0).1 (by decide +kernel)).2
  have bound : (shuffled.rank 0).2.val < 3 := (shuffled.rank 0).2.isLt
  omega

/-- Two one-base rows in a padded block space. Varying the identifiers and contigs separates
positional irredundancy, coverage, and the at-most-one-row condition. -/
private abbrev pair (splitContig sameBlock : Bool) : Assembly (fun _ : Fin 2 ↦ 2) where
  contigs := 2
  length _ := 1
  rows := 2
  contig r := if splitContig then r else 0
  block r := if sameBlock then 0 else r
  start _ := 0
  reverse r := r == 1
  occupied _ := {0}
  nonempty _ := Finset.singleton_nonempty _
  bounded := by decide

private theorem invalid_overlap : ¬ (pair false false).Irredundant := by
  intro h
  have e := h (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) 0 (by decide) (by decide)
  exact (by decide : (0 : Fin 2) ≠ 1) e

private theorem missing_contig : ¬ (pair false false).Complete := by
  unfold Assembly.Complete
  decide +kernel

private theorem duplicate_across_contigs : ¬ (pair true true).Valid := by
  intro h
  exact (by decide : (0 : Fin 2) ≠ 1) (h.oneRow (a₁ := (0 : Fin 2)) (a₂ := (1 : Fin 2)) rfl)

/-- All-gap *columns* may be retained as padding, unlike all-gap rows. -/
private theorem padding_unused : ∀ (r : Fin 2), (1 : Fin 2) ∉ (pair true false).occupied r := by
  decide +kernel

private theorem no_empty_row {n : ℕ} {w : Fin n → ℕ} (A : Assembly w) (r : Fin A.rows) :
    A.occupied r ≠ ∅ := (A.nonempty r).ne_empty

end Cslib.Bioinformatics.Alignment.Supergenome.Tests

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.StanleyStembridge.Listing
public import MathlibExt.Combinatorics.StanleyStembridge.Attach
import Mathlib.Data.Fintype.EquivFin

/-!
# The two classes of a mixed-level part

The row class is chosen to be no larger than the column class. Either may be the lower class.
All other vertices and comparisons will stay fixed when this part is replaced.
-/

namespace StanleyStembridge.Listing

variable {V : Type*}

/-- The incomparability graph of a listed order. -/
@[expose] public def graph (L : Listing V) : SimpleGraph V where
  Adj x y := x ≠ y ∧ ¬ L.Before x y ∧ ¬ L.Before y x
  symm := ⟨fun _ _ ⟨hn, hxy, hyx⟩ => ⟨hn.symm, hyx, hxy⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Vertices of one level of one specified part. -/
public abbrev Slice (L : Listing V) (k l : ℕ) := {x : V // L.part x = k ∧ L.level x = l}

/-- A part displayed as two enumerated neighboring levels with no omitted vertices. -/
public structure Block (L : Listing V) (m n : ℕ) where
  /-- Number of the displayed part. -/
  slot : ℕ
  /-- Level of the row vertices. -/
  rl : ℕ
  /-- Level of the column vertices. -/
  cl : ℕ
  /-- The two levels are distinct and consecutive. -/
  adjacent : rl + 1 = cl ∨ cl + 1 = rl
  /-- Enumeration of the row vertices. -/
  rowIso : Fin m ≃ Slice L slot rl
  /-- Enumeration of the column vertices. -/
  colIso : Fin n ≃ Slice L slot cl
  /-- No other level occurs in this part. -/
  covers : ∀ x, L.part x = slot → L.level x = rl ∨ L.level x = cl

/-- A listing either already has only one-level parts, or has a block with two nonempty
classes, enumerated with the smaller class first. -/
public theorem one_level_or_block [Finite V] (L : Listing V) :
    (∀ x y, L.part x = L.part y → L.level x = L.level y) ∨
    ∃ m n, m ≤ n ∧ 0 < m ∧ Nonempty (Block L m n) := by
  classical
  let enumeration : Fintype V := Fintype.ofFinite V
  by_cases h : ∀ x y, L.part x = L.part y → L.level x = L.level y
  · exact .inl h
  right
  push Not at h
  obtain ⟨x, y, he, hn⟩ := h
  let k := L.part x
  let A := Slice L k (L.level x)
  let B := Slice L k (L.level y)
  have hne : L.level x + 1 = L.level y ∨ L.level y + 1 = L.level x := by
    have h₁ := L.levels_close x y he; have h₂ := L.levels_close y x he.symm; omega
  have hc (z : V) (hz : L.part z = k) : L.level z = L.level x ∨ L.level z = L.level y := by
    have h₁ := L.levels_close x z hz.symm; have h₂ := L.levels_close z x hz
    have h₃ := L.levels_close y z (he.symm.trans hz.symm)
    have h₄ := L.levels_close z y (hz.trans he)
    omega
  let m := Fintype.card A
  let n := Fintype.card B
  by_cases hmn : m ≤ n
  · have ha : Nonempty A := ⟨⟨x, rfl, rfl⟩⟩
    exact ⟨m,n,hmn,Fintype.card_pos_iff.mpr ha,
      ⟨⟨k, _, _, hne, (Fintype.equivFin A).symm, (Fintype.equivFin B).symm, hc⟩⟩⟩
  · have hb : Nonempty B := ⟨⟨y, he.symm, rfl⟩⟩
    exact ⟨n,m,by omega,Fintype.card_pos_iff.mpr hb,
      ⟨⟨k, _, _, hne.symm, (Fintype.equivFin B).symm, (Fintype.equivFin A).symm,
        fun z hz => (hc z hz).symm⟩⟩⟩

namespace Block

variable {L : Listing V} {m n : ℕ}

/-- Row embedding into the ambient vertices. -/
@[expose] public def row (b : Block L m n) : Fin m ↪ V := b.rowIso.toEmbedding.trans (.subtype _)

/-- Column embedding into the ambient vertices. -/
@[expose] public def col (b : Block L m n) : Fin n ↪ V := b.colIso.toEmbedding.trans (.subtype _)

/-- Part and level of a row vertex. -/
public theorem row_spec (b : Block L m n) (i : Fin m) :
    L.part (b.row i) = b.slot ∧ L.level (b.row i) = b.rl := (b.rowIso i).property

/-- Part and level of a column vertex. -/
public theorem col_spec (b : Block L m n) (j : Fin n) :
    L.part (b.col j) = b.slot ∧ L.level (b.col j) = b.cl := (b.colIso j).property

/-- The two displayed classes are disjoint. -/
public theorem row_ne_col (b : Block L m n) (i : Fin m) (j : Fin n) : b.row i ≠ b.col j := by
  intro he
  have hh := congrArg L.level he
  rw [(b.row_spec i).2, (b.col_spec j).2] at hh
  rcases b.adjacent with h | h <;> omega

/-- Any two vertices in the part on different levels form a row-column pair in one order. -/
public theorem cross_cases (b : Block L m n) {x y : V} (hx : L.part x = b.slot)
    (hy : L.part y = b.slot) (hn : L.level x ≠ L.level y) :
    ∃ i j, (x = b.row i ∧ y = b.col j) ∨ (x = b.col j ∧ y = b.row i) := by
  have hr {x : V} (hp : L.part x = b.slot) (hl : L.level x = b.rl) : ∃ i, x = b.row i :=
    ⟨b.rowIso.symm ⟨x,hp,hl⟩, (congrArg Subtype.val (b.rowIso.apply_symm_apply ⟨x,hp,hl⟩)).symm⟩
  have hc {x : V} (hp : L.part x = b.slot) (hl : L.level x = b.cl) : ∃ j, x = b.col j :=
    ⟨b.colIso.symm ⟨x,hp,hl⟩, (congrArg Subtype.val (b.colIso.apply_symm_apply ⟨x,hp,hl⟩)).symm⟩
  rcases b.covers x hx with hxr | hxc <;> rcases b.covers y hy with hyr | hyc
  · exact (hn (hxr.trans hyr.symm)).elim
  · obtain ⟨i,hi⟩ := hr hx hxr; obtain ⟨j,hj⟩ := hc hy hyc; exact ⟨i,j,.inl ⟨hi,hj⟩⟩
  · obtain ⟨j,hj⟩ := hc hx hxc; obtain ⟨i,hi⟩ := hr hy hyr; exact ⟨i,j,.inr ⟨hj,hi⟩⟩
  · exact (hn (hxc.trans hyc.symm)).elim

end Block
end StanleyStembridge.Listing

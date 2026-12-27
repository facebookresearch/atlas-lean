/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import CSLibExt.Complexity.NPComplete.OrientalHouse.PaintMap

/-!
# Reading the actual patch table

Split the cell into its block and corner to select the paint. Only the
first patch overrides the two cells of the cut. Neither the switch rows
nor the seeds lie on this block.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.OrientalHouse

open Block Tile

/-- The fixed paint table with the argument order used by the stencil. -/
noncomputable def paint (pre : Before) (l : Location) (p : Point) : Paint :=
  let x := (cell_split p).choose
  draw pre l x.1 x.2

namespace Plan

variable (P : Plan) (pre : Before)

/-- The pair read from an arbitrary cell of the drawing. -/
noncomputable def inkAt (p : Point) :=
  let i := p.2.toNat / Stamp.height
  let j := p.1.toNat / Stamp.width
  (Stamp.sheet (paint pre)).ink (P.flags i j) (Stamp.rc (p - Stamp.shift i j))

private theorem ink_shift (i j) {p} (hp : Stamp.Inside p) :
    P.inkAt pre (Stamp.shift i j + p) =
      (Stamp.sheet (paint pre)).ink (P.flags i j) (Stamp.rc p) := by
  have div (a n : ℕ) (x : ℤ) (lo : 0 ≤ x) (hi : x < n) :
      ((n : ℤ) * a + x).toNat / n = a := by
    rw [show ((n : ℤ) * a + x).toNat = n * a + x.toNat by
      rw [← Int.ofNat_inj, Nat.cast_add, Nat.cast_mul, Int.toNat_of_nonneg lo,
        Int.toNat_of_nonneg (by positivity)]]
    rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
  simp only [inkAt, Stamp.shift, Prod.fst_add, Prod.snd_add, div j _ _ hp.1 hp.2.1,
    div i _ _ hp.2.2.1 hp.2.2.2, add_sub_cancel_left]

theorem read_at (x : Cell (Stamp.board (paint pre) P)) :
    entry (Stamp.board (paint pre) P) x = P.inkAt pre (pos x) := by
  obtain ⟨i, j, p, -, -, inside, eq⟩ := Stamp.decompose _ P x
  rw [Stamp.read _ _ inside eq, eq, P.ink_shift pre i j inside]

theorem at_cut : P.inkAt pre (corner Stamp.cutBlock 0) = (3, 0) ∧
    P.inkAt pre (corner Stamp.cutBlock 1) = (2, Block.code 2) := by
  have zero (d : Fin 4) : P.inkAt pre (corner Stamp.cutBlock d) =
      (Stamp.sheet (paint pre)).ink (P.flags 0 0) (Stamp.rc (corner Stamp.cutBlock d)) := by
    have hp : Stamp.Inside (corner Stamp.cutBlock d) :=
      (Stamp.inside_iff _ _).mpr (by unfold Within; decide +kernel)
    simpa only [show Stamp.shift 0 0 = 0 by decide, zero_add] using P.ink_shift pre 0 0 hp
  rw [zero, zero]
  exact ⟨rfl, rfl⟩

theorem regular {q : Point} {d : Fin 4} (hp : Within (index q)) (i j)
    (nz : corner (move i j + q) d ≠ corner Stamp.cutBlock 0)
    (ns : corner (move i j + q) d ≠ corner Stamp.cutBlock 1) :
    P.inkAt pre (corner (move i j + q) d) =
      (draw pre (P.flags i j) q d).encode (Stamp.rc (corner q d)) := by
  have on := (Stamp.inside_iff q d).mpr hp
  rw [corner_move, P.ink_shift pre i j on]
  let S := Stamp.sheet (paint pre)
  have raw : S.paint (P.flags i j) (Stamp.rc (corner q d)) = draw pre (P.flags i j) q d := by
    let p := corner q d
    have e : ((↑p.1.toNat, ↑p.2.toNat) : Point) = p := Prod.ext (Int.toNat_of_nonneg on.1)
      (Int.toNat_of_nonneg on.2.2.1)
    change paint pre _ (p.1.toNat, p.2.toNat) = _
    have split : (cell_split p).choose = (q, d) :=
      ((cell_split p).choose_spec.2 (q, d) rfl).symm
    rw [e, paint, split]
  change S.ink _ _ = _
  rw [Sheet.ink, raw]
  split
  · next h =>
    simp only [flags, locatePatch, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [show move 0 0 = 0 by decide, zero_add] at nz ns
    have avoid (a : Fin 4) (ne : corner q d ≠ corner Stamp.cutBlock a) :
        Stamp.rc (corner q d) ≠ Stamp.rc (corner Stamp.cutBlock a) := by
      have other := (Stamp.inside_iff Stamp.cutBlock a).mpr (by unfold Within; decide +kernel)
      intro eq
      apply ne
      obtain ⟨a, b⟩ := Prod.mk.inj eq
      unfold Stamp.Inside at on other
      apply Prod.ext <;> omega
    have notS : Stamp.rc (corner q d) ≠ S.s := avoid 1 ns
    have notZ : Stamp.rc (corner q d) ≠ S.z := avoid 0 nz
    rw [ite_eq_right notS, ite_eq_right notZ]
  rfl

theorem not_cut {h} {p : Point} (hp : Core.Inside (P.span h) p) (ne : p.2 ≠ -25) :
    P.atBlock h p ≠ Stamp.cutBlock := by
  intro eq
  have site := (P.placed h hp).2.1.symm
  rw [eq, show index Stamp.cutBlock = dilate (64, 0) by decide] at site
  have rot : P.angle h = 2 := by
    have t : P.drawing.template (P.drawing.rep (P.station h)) = ⟨.north, 2⟩ := by
      rw [← P.cut_template, Drawing.template, Drawing.template, (P.drawing.rep_spec _).1,
        site, P.first_spec.1]
    exact congrArg Template.turn t
  have loc := (P.placed h hp).2.2
  rw [eq, rot, show localPoint Stamp.cutBlock 2 = (-11, 185) by decide] at loc
  have heights (m) : ∀ w ∈ wheels m, w.origin.2 = 98 ∨ w.origin.2 = 210 := by
    cases m <;> decide +kernel
  have ht := heights _ _ (P.drawing.wheel_mem h)
  have span := (P.span_bounds h).2
  simp only [Prod.ext_iff, Prod.snd_add, Prod.fst_add] at loc
  unfold Core.Inside at hp
  omega

theorem marked_rows : P.MarkedRows (P.inkAt pre) := by
  intro h j
  have read (d c) (role : d = face j ∧ c = Switch.sourceClue (frame (P.angle h)) j ∨
      d = face j + 1 ∧ c = Switch.sinkClue (frame (P.angle h)) j) :
      P.inkAt pre (place (P.baseBlock h) (P.angle h) (corner (Core.column j, 0) d)) = (6, c) := by
    obtain ⟨lo, hi⟩ := column_bounds j
    have on : Core.Inside (P.span h) (Core.column j, 0) := by unfold Core.Inside; omega
    obtain ⟨i, k, q, hr, hc, hp, eq⟩ := P.block_decompose _ (P.placed h on).1
    have off (e) : corner (move i k + q) (P.angle h + d) ≠ corner Stamp.cutBlock e := by
      rw [← eq]
      exact fun same => P.not_cut on (by change (0 : ℤ) ≠ -25; decide) (corner_inj same).1
    rw [Block.tile]
    change P.inkAt pre (corner (P.atBlock h (Core.column j, 0)) (P.angle h + d)) = _
    rw [eq, P.regular pre hp i k (off 0) (off 1)]
    obtain ⟨found, unique⟩ := P.slot_paint j d c role
    have query (z) := P.read_core hr hc hp (P.angle h + d) (hubAt z)
    rw [eq] at found unique
    have present : ∃ z, (P.flags i k).coreAt q (P.angle h + d) (hubAt z) :=
      found.imp fun z => (query z).mpr
    rw [draw, dite_eq_left present]
    exact Prod.ext rfl (unique _ ((query _).mp present.choose_spec))
  rw [← (Block.pair j).2, ← (Block.pair j).1]
  exact ⟨read _ _ (.inr ⟨rfl, rfl⟩), read _ _ (.inl ⟨rfl, rfl⟩)⟩

end Plan

end MetaMathlibExt.Complexity.NPComplete.OrientalHouse

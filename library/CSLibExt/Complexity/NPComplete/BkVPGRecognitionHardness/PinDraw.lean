/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BkVPGRecognitionHardness.Stair
public import CSLibExt.Complexity.NPComplete.BkVPGRecognitionHardness.Pins

/-!
# Drawing a pin

The walls of the grid mesh as short straight segments around the scaled grid, and the hosts and
partners as walks through the centres of the cells of their staircases, ten unit steps per cell.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.BkVPGRecognition.Internal

open MetaMathlibExt.Complexity.NPComplete.BkVPGRecognition

/- One unit step right (`true`) or up (`false`). -/
def stepB (d : Bool) (p : ℕ × ℕ) : ℕ × ℕ := if d then (p.1 + 1, p.2) else (p.1, p.2 + 1)

/- The walk from `p` along a word of unit steps. -/
def walkPts (p : ℕ × ℕ) : List Bool → List (ℕ × ℕ)
  | [] => [p]
  | d :: ds => p :: walkPts (stepB d p) ds

private theorem walkPts_sum (p : ℕ × ℕ) : ∀ (ds : List Bool), ∀ q ∈ walkPts p ds,
    p.1 + p.2 ≤ q.1 + q.2
  | [], q, hq => by rw [List.mem_singleton.mp hq]
  | d :: ds, q, hq => by
    simp only [walkPts, List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact le_rfl
    · have := walkPts_sum (stepB d p) ds q hq
      unfold stepB at this; split_ifs at this <;> simp at this <;> omega

private theorem walkPts_head_not_mem (p : ℕ × ℕ) (d : Bool) (ds : List Bool) :
    p ∉ walkPts (stepB d p) ds := by
  intro h
  have := walkPts_sum _ ds p h
  unfold stepB at this; split_ifs at this <;> simp at this

theorem isGridPath_walkPts (p : ℕ × ℕ) (ds : List Bool) : IsGridPath (walkPts p ds) := by
  induction ds generalizing p with
  | nil => exact ⟨by simp [walkPts], by simp [walkPts], by simp [walkPts]⟩
  | cons d ds ih =>
    obtain ⟨h1, h2, h3⟩ := ih (stepB d p)
    refine ⟨by simp [walkPts], List.nodup_cons.mpr ⟨walkPts_head_not_mem p d ds, h2⟩, ?_⟩
    simp only [walkPts]
    cases ds with
    | nil => simp [walkPts, stepB, GridAdj]; cases d <;> simp
    | cons d' ds' =>
      simp only [walkPts] at h3 ⊢
      refine List.isChain_cons_cons.mpr ⟨?_, h3⟩
      unfold stepB; split_ifs <;> simp [GridAdj]

/- Number of changes of direction in a word. -/
def turns : List Bool → ℕ
  | d :: d' :: ds => (if d = d' then 0 else 1) + turns (d' :: ds)
  | _ => 0

private theorem walkPts_eq_cons (q : ℕ × ℕ) (ds : List Bool) :
    ∃ rest, walkPts q ds = q :: rest := by
  cases ds <;> exact ⟨_, rfl⟩

theorem bends_walkPts (p : ℕ × ℕ) : ∀ ds : List Bool, bends (walkPts p ds) = turns ds
  | [] => rfl
  | [_] => rfl
  | d :: d' :: ds => by
    have ih := bends_walkPts (stepB d p) (d' :: ds)
    obtain ⟨rest, hr⟩ := walkPts_eq_cons (stepB d' (stepB d p)) ds
    simp only [walkPts] at ih ⊢
    rw [hr] at ih ⊢
    rw [bends_cons_cons_cons, ih, turns]
    congr 1
    unfold stepB
    cases d <;> cases d' <;> simp

/- The last point of a walk. -/
private def endPt (p : ℕ × ℕ) : List Bool → ℕ × ℕ
  | [] => p
  | d :: ds => endPt (stepB d p) ds

private theorem mem_walkPts_append (p : ℕ × ℕ) (ds es : List Bool) (q : ℕ × ℕ) :
    q ∈ walkPts p (ds ++ es) ↔ q ∈ walkPts p ds ∨ q ∈ walkPts (endPt p ds) es := by
  induction ds generalizing p with
  | nil =>
    simp only [List.nil_append, walkPts, endPt, List.mem_singleton]
    constructor
    · exact Or.inr
    · rintro (rfl | h)
      · obtain ⟨rest, hr⟩ := walkPts_eq_cons q es; rw [hr]; exact List.mem_cons_self
      · exact h
  | cons d ds ih =>
    simp only [List.cons_append, walkPts, List.mem_cons, endPt, ih]
    tauto

private theorem mem_walkPts_replicate (p : ℕ × ℕ) (n : ℕ) (d : Bool) (q : ℕ × ℕ) :
    q ∈ walkPts p (List.replicate n d) ↔
      (Seg.mk d (if d then p.2 else p.1) (if d then p.1 else p.2)
        ((if d then p.1 else p.2) + n)).Mem q := by
  induction n generalizing p with
  | zero =>
    simp only [List.replicate_zero, walkPts, List.mem_singleton, add_zero, Seg.Mem]
    cases d <;> simp [Prod.ext_iff] <;> omega
  | succ n ih =>
    simp only [List.replicate_succ, walkPts, List.mem_cons, ih, Seg.Mem]
    cases d <;> simp [stepB, Prod.ext_iff] <;> omega

private theorem endPt_append (p : ℕ × ℕ) (ds es : List Bool) :
    endPt p (ds ++ es) = endPt (endPt p ds) es := by
  induction ds generalizing p with
  | nil => rfl
  | cons d ds ih => simp [endPt, ih]

private theorem endPt_replicate (p : ℕ × ℕ) (n : ℕ) (d : Bool) :
    endPt p (List.replicate n d) = if d then (p.1 + n, p.2) else (p.1, p.2 + n) := by
  induction n generalizing p with
  | zero => cases d <;> simp [endPt]
  | succ n ih =>
    simp only [List.replicate_succ, endPt, ih]
    cases d <;> simp [stepB] <;> omega

/- The direction of the step into cell `r`: right (`true`) or up (`false`). -/
def sdir (k : ℕ) (b : Bool) (r : ℕ) : Bool := dirU k (roomOf k r) == b

theorem step_sdir (k : ℕ) (b : Bool) (r : ℕ) :
    step k b r = if sdir k b r then (1, 0) else (0, 1) := rfl

/- The centre of a cell in the drawing. -/
def centerOf (c : ℕ × ℕ) : ℕ × ℕ := (10 * c.1 + 8, 10 * c.2 + 8)

/- The word of a staircase: ten unit steps for each cell step, then `L` steps right. -/
def stairWord (k : ℕ) (b : Bool) (R L : ℕ) : List Bool :=
  (List.range R).flatMap (fun r => List.replicate 10 (sdir k b (r + 1))) ++ List.replicate L true

/- The path of a host (`b = true`) or partner (`b = false`) in the staircase with row offset `oy`:
`R` cell steps, then `L` unit steps to the right. -/
def stairPath (k oy : ℕ) (b : Bool) (R L : ℕ) : List (ℕ × ℕ) :=
  walkPts (centerOf (cell k oy b 0)) (stairWord k b R L)

/- The block of steps from the centre of cell `r` to that of cell `r + 1`. -/
def blockSeg (k oy : ℕ) (b : Bool) (r : ℕ) : Seg :=
  if sdir k b (r + 1) then ⟨true, (centerOf (cell k oy b r)).2, (centerOf (cell k oy b r)).1,
    (centerOf (cell k oy b r)).1 + 10⟩
  else ⟨false, (centerOf (cell k oy b r)).1, (centerOf (cell k oy b r)).2,
    (centerOf (cell k oy b r)).2 + 10⟩

private theorem endPt_blocks (k oy : ℕ) (b : Bool) (r : ℕ) :
    endPt (centerOf (cell k oy b 0))
      ((List.range r).flatMap fun r => List.replicate 10 (sdir k b (r + 1))) =
      centerOf (cell k oy b r) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [List.range_succ, List.flatMap_append, endPt_append, ih, List.flatMap_singleton,
      endPt_replicate, cell_succ, step_sdir]
    cases sdir k b (r + 1) <;> simp [centerOf] <;> omega

private theorem mem_blocks (k oy : ℕ) (b : Bool) (R : ℕ) (q : ℕ × ℕ) :
    q ∈ walkPts (centerOf (cell k oy b 0))
      ((List.range R).flatMap fun r => List.replicate 10 (sdir k b (r + 1))) ↔
      q = centerOf (cell k oy b 0) ∨ ∃ r < R, (blockSeg k oy b r).Mem q := by
  induction R with
  | zero => simp [walkPts]
  | succ R ih =>
    rw [List.range_succ, List.flatMap_append, mem_walkPts_append, ih, endPt_blocks,
      List.flatMap_singleton, mem_walkPts_replicate]
    constructor
    · rintro ((h | ⟨r, hr, h⟩) | h)
      · exact .inl h
      · exact .inr ⟨r, by omega, h⟩
      · refine .inr ⟨R, by omega, ?_⟩
        unfold blockSeg; split_ifs with hd <;> simp_all
    · rintro (h | ⟨r, hr, h⟩)
      · exact .inl (.inl h)
      · rcases Nat.lt_or_ge r R with h' | h'
        · exact .inl (.inr ⟨r, h', h⟩)
        · have : r = R := by omega
          subst this
          right
          unfold blockSeg at h; split_ifs at h with hd <;> simp_all

theorem mem_stairPath (k oy : ℕ) (b : Bool) (R L : ℕ) (q : ℕ × ℕ) :
    q ∈ stairPath k oy b R L ↔ q = centerOf (cell k oy b 0) ∨ (∃ r < R, (blockSeg k oy b r).Mem q) ∨
      (Seg.mk true (centerOf (cell k oy b R)).2 (centerOf (cell k oy b R)).1
        ((centerOf (cell k oy b R)).1 + L)).Mem q := by
  unfold stairPath stairWord
  rw [mem_walkPts_append, endPt_blocks, mem_walkPts_replicate, mem_blocks]
  simp only [ite_true]
  exact or_assoc

/- Abscissa of the vertical edge `(i, j)` and of its connectors. -/
def xv (i j : ℕ) : ℕ := if j % 2 = 0 then 10 * i + 4 else 10 * i + 2

/- The drawing of a wall of the grid mesh. -/
def wallSeg : MWall (ℕ × ℕ) ((ℕ × ℕ) × Bool) → Seg
  | .vert (i, j) => ⟨true, 10 * j + 3, 10 * i + 1, 10 * i + 5⟩
  | .edge ((i, j), false) => ⟨true, 10 * j + 3, 10 * i + 7, 10 * i + 9⟩
  | .edge ((i, j), true) => ⟨false, xv i j, 10 * j + 5, 10 * j + 11⟩
  | .conn z ((i, j), false) =>
    if z = (i, j) then ⟨true, 10 * j + 3, 10 * i + 5, 10 * i + 7⟩
    else ⟨true, 10 * j + 3, 10 * i + 9, 10 * i + 11⟩
  | .conn z ((i, j), true) =>
    if z = (i, j) then ⟨false, xv i j, 10 * j + 3, 10 * j + 5⟩
    else ⟨false, xv i j, 10 * j + 11, 10 * j + 13⟩

theorem wallSeg_le (w : MWall (ℕ × ℕ) ((ℕ × ℕ) × Bool)) : (wallSeg w).a ≤ (wallSeg w).b := by
  rcases w with ⟨i, j⟩ | ⟨⟨i, j⟩, _ | _⟩ | ⟨z, ⟨i, j⟩, _ | _⟩ <;> simp only [wallSeg] <;>
    (try split_ifs) <;> simp

/- **Two different existing walls of the grid mesh meet exactly when they are adjacent.** -/
set_option maxHeartbeats 4000000 in
-- every kind of wall is compared with every other one
theorem wall_meets {W H : ℕ} {w w' : MWall (ℕ × ℕ) ((ℕ × ℕ) × Bool)} (hw : gOk W H w)
    (hw' : gOk W H w') (hne : w ≠ w') : (wallSeg w).Meets (wallSeg w') ↔ w.Adj w' := by
  rcases w with ⟨i, j⟩ | ⟨⟨i, j⟩, _ | _⟩ | ⟨z, ⟨i, j⟩, _ | _⟩ <;>
  rcases w' with ⟨i', j'⟩ | ⟨⟨i', j'⟩, _ | _⟩ | ⟨z', ⟨i', j'⟩, _ | _⟩ <;>
  simp only [gOk, gEnds, Bool.false_eq_true, ite_false, ite_true] at hw hw' <;>
  simp only [ne_eq, MWall.vert.injEq, MWall.edge.injEq, MWall.conn.injEq, Prod.mk.injEq,
    reduceCtorEq, not_false_eq_true, not_and] at hne <;>
  (obtain ⟨hw1, hz | hz⟩ := hw) <;> (obtain ⟨hw1', hz' | hz'⟩ := hw') <;>
  (try subst hz) <;> (try subst hz') <;>
  simp only [wallSeg, Seg.Meets, MWall.Adj, xv, Prod.mk.injEq, ite_true, ite_false, true_and,
    and_true, Bool.true_eq_false, Bool.false_eq_true] <;>
  (try split_ifs) <;> simp_all <;> omega

/- A block meets a valid wall exactly when the wall is the door it crosses. -/
theorem block_wall (k oy : ℕ) (b : Bool) (r : ℕ) {W H : ℕ}
    {w : MWall (ℕ × ℕ) ((ℕ × ℕ) × Bool)} (hw : gOk W H w) :
    (∃ p, (blockSeg k oy b r).Mem p ∧ (wallSeg w).Mem p) ↔ w = .edge (door k oy b (r + 1)) := by
  rw [Seg.meets_iff (by unfold blockSeg; split_ifs <;> simp) (wallSeg_le w)]
  unfold blockSeg door
  rw [cell_succ, step_sdir]
  generalize cell k oy b r = c
  obtain ⟨X, Y⟩ := c
  cases hd : sdir k b (r + 1) <;>
  rcases w with ⟨i, j⟩ | ⟨⟨i, j⟩, _ | _⟩ | ⟨z, ⟨i, j⟩, _ | _⟩ <;>
  simp only [gOk, gEnds, Bool.false_eq_true, ite_false, ite_true] at hw <;>
  (obtain ⟨hw1, hz | hz⟩ := hw) <;> (try subst hz) <;>
  simp only [wallSeg, Seg.Meets, centerOf, xv, MWall.edge.injEq, Prod.mk.injEq, reduceCtorEq,
    Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false, and_true, true_and, and_false,
    ite_true, ite_false] <;>
  (try split_ifs) <;> constructor <;> intro h <;> (try simp only at h ⊢) <;> omega

theorem center_not_wall (c : ℕ × ℕ) (w : MWall (ℕ × ℕ) ((ℕ × ℕ) × Bool)) :
    ¬ (wallSeg w).Mem (centerOf c) := by
  obtain ⟨X, Y⟩ := c
  rcases w with ⟨i, j⟩ | ⟨⟨i, j⟩, _ | _⟩ | ⟨z, ⟨i, j⟩, _ | _⟩ <;>
  simp only [wallSeg, Seg.Mem, centerOf, xv] <;> (split_ifs) <;> simp <;> omega

end MetaMathlibExt.Complexity.NPComplete.BkVPGRecognition.Internal

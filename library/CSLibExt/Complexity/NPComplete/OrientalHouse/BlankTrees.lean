/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import CSLibExt.Complexity.NPComplete.OrientalHouse.Overlay

/-!
# Attaching blank tiles

In each patch, head for the tile of its north lead. Inside a blank tile walk
first to offset 60 on the chosen side. Crossing that side enters the next
tile at offset −60. A tile step outweighs any shortest path inside one tile.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.OrientalHouse.BlankTrees

open Tile Block

/-- A side away from all five physical wire offsets. -/
def Clear (p : Point) (d : Fin 4) := p = put (index p) 0 (rimBlock d 60) ∨
  p = put (index p) 0 (rimBlock d (-60))

/-- Attachment sides in one patch, determined by its active tile set and block coordinates. -/
noncomputable def touch (live : Point → Prop) (p : Point) (d : Fin 4) : Prop :=
  (¬live (index p) ∧ d = route p) ∨
  (Plan.Within (index (p + delta d)) ∧ ¬live (index (p + delta d)) ∧ d + 2 = route (p + delta d))
where
  toward (a b : Point) : Fin 4 := ⟨heading a b, by unfold heading; split_ifs <;> decide⟩
  route (x : Point) : Fin 4 :=
    let e := toward (index x) (dilate (64, 0))
    let y := localPoint x 0
    if y = rimBlock e 60 then e else toward y (rimBlock e 60)

open touch

/-- The global active mask, in tile coordinates. -/
def live (P : Plan) (v : Point) := v ∈ Set.range P.tileOf

private def gap (p q : Point) := (p.1 - q.1).natAbs + (p.2 - q.2).natAbs

private noncomputable def depth (p : Point) :=
  let v := index p
  let a := dilate (64, 0)
  1100 * gap v a + gap (localPoint p 0) (rimBlock (toward v a) 60)

private theorem closer {b : Box} {p q : Point} (hp : b.Has p) (hq : b.Has q) (hne : p ≠ q) :
    b.Has (p + delta (toward p q)) ∧ gap (p + delta (toward p q)) q < gap p q := by
  simp only [Box.Has, ne_eq, Prod.ext_iff] at hp hq hne
  simp only [toward, heading]
  split_ifs <;> simp [Box.Has, delta, gap] <;> omega

private theorem advance (p : Point) (hp : Plan.Within (index p)) (hne : index p ≠ dilate (64, 0)) :
    let d := route p
    let q := p + delta d
    Plan.Within (index q) ∧ depth q < depth p ∧ (index q = index p ∨ Clear q (d + 2)) := by
  have rim : ∀ i, square.Has (rimBlock i 60) ∧ square.Has (rimBlock i (-60)) := by
    unfold Box.Has
    decide
  obtain ⟨hx, ex⟩ := Tile.split p 0
  generalize hv : index p = v at hp hne ex
  generalize localPoint p 0 = x at hx ex
  subst p
  simp only [route, depth, index_put _ _ _ hx, local_put _ _ _ hx]
  let d := toward v (dilate (64, 0))
  by_cases h : x = rimBlock d 60
  · rw [ite_eq_left h, h, match_rim]
    have atRim := (rim (d + 2)).2
    rw [index_put _ _ _ atRim, local_put _ _ _ atRim]
    have step := closer (b := ⟨(0, 0), (1535, 13055)⟩) (p := v)
      (by simp only [Plan.Within] at hp; simp only [Box.Has]; omega) (by unfold Box.Has; decide) hne
    rw [show toward v (dilate (64, 0)) = d from rfl] at step
    have bound (a b : Point) (ha : square.Has a) (hb : square.Has b) : gap a b < 1100 := by
      simp only [square, Box.Has] at ha hb
      unfold gap
      omega
    refine ⟨?_, ?_, .inr (.inr ?_)⟩
    · simp only [Box.Has] at step
      unfold Plan.Within
      omega
    · have := bound _ _ atRim (rim (toward (v + delta d) (dilate (64, 0)))).1
      omega
    · rw [index_put _ _ _ atRim]
  · obtain ⟨hs, lt⟩ := closer hx (rim d).1 h
    rw [ite_eq_right h, ← zero_add (toward x (rimBlock d 60)), ← Tile.step,
      index_put _ _ _ hs, local_put _ _ _ hs]
    exact ⟨hp, Nat.add_lt_add_left lt _, .inl rfl⟩

private def shift (i j : ℕ) := center (Plan.offset i j) - (260, 260)

private def reduce (p : Point) : Point := (p.1 % (521 * 1536), p.2 % (521 * 13056))

private theorem index_shift (i j : ℕ) (p : Point) :
    index (shift i j + p) = Plan.offset i j + index p := by
  simp only [index, shift, center, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
    Prod.snd_sub]
  omega

private theorem reduce_shift {p : Point} (hp : Plan.Within (index p)) (i j : ℕ) :
    reduce (shift i j + p) = p := by
  simp only [Plan.Within, index] at hp
  simp only [reduce, shift, center, Plan.offset, Prod.ext_iff, Prod.fst_add, Prod.snd_add,
    Prod.fst_sub, Prod.snd_sub]
  omega

private theorem in_patch {P : Plan} {i j : ℕ} (hi : i < P.rows) (hj : j < P.cols) {p : Point}
    (hp : Plan.Within (index p)) : P.InGrid (shift i j + p) := by
  rw [P.in_grid, index_shift]
  simp only [Plan.Within] at hp
  simp only [Plan.OnBoard, Plan.offset, Prod.fst_add, Prod.snd_add]
  omega

private theorem decompose {P : Plan} {p : Point} (hp : P.InGrid p) :
    ∃ i j, i < P.rows ∧ j < P.cols ∧ p = shift i j + reduce p := by
  refine ⟨(p.2 / (521 * 13056)).toNat, (p.1 / (521 * 1536)).toNat, ?_⟩
  unfold Plan.InGrid at hp
  simp only [shift, center, Plan.offset, reduce, Prod.ext_iff, Prod.fst_add, Prod.snd_add,
    Prod.fst_sub, Prod.snd_sub]
  omega

private theorem reduced (p : Point) : Plan.Within (index (reduce p)) := by
  simp only [reduce, index, Plan.Within]
  omega

private theorem clear_shift {p : Point} {d : Fin 4} (h : Clear p d) (i j : ℕ) :
    Clear (shift i j + p) d := by
  unfold Clear at h ⊢
  rw [index_shift]
  apply Or.imp _ _ h <;> intro e <;>
    simp only [shift, put, center, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
      Prod.snd_sub] at e ⊢ <;> omega

/-- A local rule for attaching the empty tiles toward the north lead of each patch.
The mask argument is used only on tiles in the patch. Active endpoints lie on spare rim sides. -/
theorem attach (P : Plan)
    (anchor : ∀ i j, i < P.rows → j < P.cols → live P (Plan.offset i j + dilate (64, 0)))
    (empty : ∀ p, P.InGrid p → ¬live P (index p) → P.white p)
    (rim : ∀ p d, P.InGrid p → Clear p d → P.white p) :
    ∃ edge : Point → Fin 4 → Prop,
      (∀ i j, i < P.rows → j < P.cols → ∀ (m : Point → Prop),
        (∀ v, Plan.Within v → (m v ↔ live P (Plan.offset i j + v))) →
        ∀ p d, Plan.Within (index p) →
          (edge (center (Plan.offset i j) - (260, 260) + p) d ↔ touch m p d)) ∧
      (∀ p d, edge p d → P.white p ∧ P.white (p + delta d) ∧ edge (p + delta d) (d + 2) ∧
        (live P (index p) → Clear p d ∧ ¬live P (index (p + delta d)))) ∧
      ∀ bond, (∀ b : (P.mat bond).White, ¬live P (index b.val) → ∀ d,
        ((P.mat bond).Used b d ↔ edge b.val d)) →
        ∃ f, ContourTransfer.Filler (P.mat bond).seams (fun b => live P (index b.val)) f := by
  let down (p : Point) (d : Fin 4) := P.InGrid p ∧ ¬live P (index p) ∧ d = route (reduce p)
  let edge (p : Point) (d : Fin 4) := down p d ∨ down (p + delta d) (d + 2)
  have flip (p : Point) (d : Fin 4) : p + delta d + delta (d + 2) = p := by
    rw [show ∀ t : Fin 4, delta (t + 2) = -delta t by decide, add_neg_cancel_right]
  have twice : ∀ d : Fin 4, d + 2 + 2 = d := by decide
  have descend (p d) (h : down p d) :
      let q := p + delta d
      reduce q = reduce p + delta d ∧ depth (reduce q) < depth (reduce p) ∧ P.white q ∧
      (live P (index q) → Clear q (d + 2)) := by
    obtain ⟨hp, off, rfl⟩ := h
    obtain ⟨i, j, hi, hj, eq⟩ := decompose hp
    have idx := congrArg index eq
    rw [index_shift] at idx
    have ne : index (reduce p) ≠ dilate (64, 0) := fun he =>
      off (by rw [idx, he]; exact anchor i j hi hj)
    obtain ⟨hq, lt, hit⟩ := advance _ (reduced p) ne
    let d := route (reduce p)
    let q := reduce p + delta d
    have target : p + delta d = shift i j + q := by rw [← add_assoc, ← eq]
    have clear (on : live P (index (shift i j + q))) : Clear (shift i j + q) (d + 2) := by
      apply clear_shift
      apply hit.resolve_left
      intro same
      rw [index_shift, same, ← idx] at on
      exact off on
    dsimp only
    rw [target, reduce_shift hq]
    refine ⟨rfl, lt, ?_, clear⟩
    by_cases on : live P (index (shift i j + q))
    · exact rim _ _ (in_patch hi hj hq) (clear on)
    exact empty _ (in_patch hi hj hq) on
  refine ⟨edge, ?_, ?_, ?_⟩
  · intro i j hi hj m hm p d hp
    have local_down (x e) (hx : Plan.Within (index x)) :
        down (shift i j + x) e ↔ ¬m (index x) ∧ e = route x := by
      simp only [down, in_patch hi hj hx, true_and, index_shift, hm _ hx, reduce_shift hx]
    change down (shift i j + p) d ∨ down (shift i j + p + delta d) (d + 2) ↔ _
    rw [add_assoc, local_down p d hp]
    apply or_congr Iff.rfl
    constructor
    · intro h
      have eq := (descend _ _ h).1
      rw [add_assoc, flip, reduce_shift hp] at eq
      have hq : Plan.Within (index (p + delta d)) := by
        have back (x : Point) : x + delta (d + 2) + delta d = x := by
          simpa only [twice] using flip x (d + 2)
        rw [eq, back]
        exact reduced _
      exact ⟨hq, (local_down _ _ hq).mp h⟩
    · rintro ⟨hq, h⟩
      exact (local_down _ _ hq).mpr h
  · rintro p d (h | h)
    · refine ⟨empty _ h.1 h.2.1, (descend _ _ h).2.2.1, .inr ?_, fun on => (h.2.1 on).elim⟩
      rwa [flip, twice]
    · have step := (descend _ _ h).2.2
      rw [flip, twice] at step
      exact ⟨step.1, empty _ h.1 h.2.1, .inl h, fun on => ⟨step.2 on, h.2.1⟩⟩
  · intro bond matched
    refine ⟨fun b => depth (reduce b.val), ?_⟩
    intro b off
    let d := route (reduce b.val)
    have hd : down b.val d := ⟨b.property.1, off, rfl⟩
    have used := (matched b off d).mpr (.inl hd)
    refine ⟨d, .inr ?_, ?_⟩
    · simp only [Sewing.seams, (P.mat bond).cross used]
      exact (descend _ _ hd).2.1
    intro e ne crossed
    have he : (P.mat bond).Used b e := by_contra fun h => crossed ((P.mat bond).fixed h)
    have back := ((matched b off e).mp he).resolve_left (fun h => ne h.2.2)
    have rise := (descend _ _ back).2.1
    rw [flip] at rise
    simp only [Sewing.seams, (P.mat bond).cross he]
    exact ⟨back.2.1, rise⟩

end MetaMathlibExt.Complexity.NPComplete.OrientalHouse.BlankTrees

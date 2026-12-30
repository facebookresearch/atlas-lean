/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UpwardPlanarityTesting.Tiling
public import CSLibExt.Complexity.NPComplete.UpwardPlanarityTesting.GridModel
import Mathlib.Tactic.Abel
import Mathlib.Tactic.IntervalCases

/-!
# The triangles in a decorated cell

On one side of a nonzero link the polygon follows the bare chain, with small switches.
On the other side it follows the parallel chain, with large switches. Include all the
ladder quadrilaterals on this latter side. The two resulting records together account
for exactly two darts per arc and two marks per private vertex.
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.UpwardPlanarityTesting.Grid.Patch

open Angle

/-- Both marks of a vertex. -/
@[expose] def both (x : Site) := mark x + mark x

private def row (w : ℕ) (z : Bool) : List (ℕ × Angle) :=
  if w = 1 then
    if z then [(1, mixed), (5, large), (6, large), (2, mixed)] else [(1, small), (2, small)]
  else if w = 2 then
    if z then [(1, mixed), (5, large), (6, large), (7, large), (8, large), (4, mixed)]
    else [(1, small), (2, small), (3, small), (4, small)]
  else []

private def inner (e : Link) (w : ℕ) (z b : Bool) : Outline :=
  (if b then row w z else (row w z).reverse).map fun t => (site e t.1, t.2)

private def fromEnd (e : Link) (b : Bool) := if b then site e 0 else site e 9

private def walk (e : Link) (w : ℕ) (z b : Bool) : Record :=
  let l := inner e w z b
  let y := fromEnd e (!b)
  side (fromEnd e b) (start l y) b + trace l b y

private def step (e : Link) (b : Bool) (i j : ℕ) (d : Bool) : Record :=
  if b then side (site e i) (site e j) d else side (site e j) (site e i) (!d)

private def bare (e : Link) (w : ℕ) (b : Bool) : Record :=
  let a := step e b
  if w = 1 then a 0 1 true + a 1 2 false + a 2 9 true
  else if w = 2 then a 0 1 true + a 1 2 false + a 2 3 true + a 3 4 false + a 4 9 true
  else a 0 9 true

private def rail (e : Link) (w : ℕ) : Record :=
  let a (i j) := pair (site e i) (site e j) true
  let m (i) := both (site e i)
  if w = 1 then a 1 5 + a 6 2 + a 6 5 + m 1 + m 2 + m 5 + m 6
  else if w = 2 then a 1 5 + a 6 2 + a 3 7 + a 8 4 + a 6 5 + a 6 7 + a 8 7 +
    m 1 + m 2 + m 3 + m 4 + m 5 + m 6 + m 7 + m 8
  else 0

private def piece (e : Link) (w : ℕ) (z b : Bool) : Record :=
  bare e w b + if z then rail e w else 0

private def quad (a b c d : Site) (f : Bool) : Record :=
  side a b f + side b c f + side c d (!f) + side d a f + mark a + mark b

private theorem fill_quad (a b c d : Site) (f : Bool) (nd : [a, b, c, d].Nodup) :
    Tiled (quad a b c d f) := by
  have h := tile (l := [(a, mixed), (b, mixed), (c, small), (d, small)]) (b := f) nd
    (by simp [finish, turn]) (by simp [excess])
  simp only [trace, start, turn, units, Bool.not_not] at h
  unfold quad
  convert h using 1
  abel

private def sq (e : Link) (i : ℕ) (d b : Bool) :=
  let a := site e i
  let u := site e (i + 1)
  let v := site e (i + 5)
  let w := site e (i + 4)
  if b then quad a u v w d else quad u a w v (!d)

private theorem fill_sq (e : Link) (i : ℕ) (d b : Bool) : Tiled (sq e i d b) := by
  cases b <;> apply fill_quad <;> simp [Function.Injective.eq_iff (site_injective e)]

private theorem attach (e : Link) (w : ℕ) (z b : Bool) (r : Record)
    (h : Tiled (r + walk e w z b)) : Tiled (r + piece e w z b) := by
  by_cases hw : w = 1 ∨ w = 2
  · rcases hw with rfl | rfl <;> cases z
    · cases b <;> convert h using 1 <;>
        simp [walk, inner, row, trace, fromEnd, start, units, turn, piece, bare, step] <;> abel
    · have g := h.add (fill_sq e 1 false b) (x := if b then site e 5 else site e 6)
        (y := if b then site e 6 else site e 5) (b := !b)
        (by cases b <;> simp [walk, inner, row, trace, start, turn, side])
        (by cases b <;> simp [sq, quad, side])
      cases b <;> convert g using 1 <;>
        simp [walk, inner, row, trace, fromEnd, start, units, turn, piece, bare, step, rail,
          sq, quad, pair, both] <;> abel
    · cases b <;> convert h using 1 <;>
        simp [walk, inner, row, trace, fromEnd, start, units, turn, piece, bare, step] <;> abel
    · have g := h.add (fill_sq e 1 false b) (x := if b then site e 5 else site e 6)
        (y := if b then site e 6 else site e 5) (b := !b)
        (by cases b <;> simp [walk, inner, row, trace, start, turn, side])
        (by cases b <;> simp [sq, quad, side])
      have j := g.add (fill_sq e 2 true b) (x := if b then site e 6 else site e 7)
        (y := if b then site e 7 else site e 6) (b := b)
        (by cases b <;> simp [walk, inner, row, trace, start, turn, side])
        (by cases b <;> simp [sq, quad, side])
      have k := j.add (fill_sq e 3 false b) (x := if b then site e 7 else site e 8)
        (y := if b then site e 8 else site e 7) (b := !b)
        (by cases b <;> simp [walk, inner, row, trace, start, turn, side])
        (by cases b <;> simp [sq, quad, side])
      cases b <;> convert k using 1 <;>
        simp [walk, inner, row, trace, fromEnd, start, units, turn, piece, bare, step, rail,
          sq, quad, pair, both] <;> abel
  · push Not at hw
    cases b <;> simpa [walk, inner, row, trace, fromEnd, start, piece, bare, step, rail,
      hw.1, hw.2] using h

private def high (i : ℤ) (b : Bool) : Bool := if b then decide (i < 0) else decide (0 ≤ i)

private def edgePath (f : Link → ℤ) (e : Link) (b : Bool) :=
  inner e (f e).natAbs (high (f e) b) b

private def arm (f : Link → ℤ) (e : Link) (b : Bool) (a : Angle) : Outline :=
  (fromEnd e b, a) :: edgePath f e b

private def path (f : Link → ℤ) (e : Link) (b : Bool) : Record :=
  walk e (f e).natAbs (high (f e) b) b

/-- The incidences assigned to the forward or backward side of a link by a signing. -/
def flank (f : Link → ℤ) (e : Link) (b : Bool) : Record :=
  piece e (f e).natAbs (high (f e) b) b

private theorem attach_path (f : Link → ℤ) (e : Link) (b : Bool) (r : Record)
    (h : Tiled (r + path f e b)) : Tiled (r + flank f e b) := attach _ _ _ _ _ h

private theorem finish_path (f : Link → ℤ) (e : Link) (b : Bool) :
    finish (edgePath f e b) b = b := by
  unfold edgePath inner row
  split_ifs <;> cases b <;> simp [finish, turn]

private theorem count_path (f : Link → ℤ) (e : Link) (b : Bool) (h : (f e).natAbs ≤ 2) :
    excess (edgePath f e b) = if b then 2 * f e else -(2 * f e) := by
  unfold edgePath
  generalize f e = i at h ⊢
  have lo : -2 ≤ i := by omega
  have hi : i ≤ 2 := by omega
  interval_cases i <;> cases b <;> simp [inner, high, row, excess]

private theorem arm_trace (f : Link → ℤ) (e : Link) (a : Angle) (b c : Bool)
    (h : turn a c = b) (x : Site) (hx : x = fromEnd e (!b)) :
    trace (arm f e b a) c x = units (fromEnd e b) a + path f e b := by
  subst x
  rw [arm, trace, h, add_assoc]
  rfl

private theorem simple_arm (f : Link → ℤ) (e : Link) (b : Bool) (a : Angle) :
    ((arm f e b a).map Prod.fst).Nodup := by
  unfold arm edgePath inner row fromEnd
  split_ifs <;> simp [Function.Injective.eq_iff (site_injective e)]

private theorem arm_site {f : Link → ℤ} {e : Link} {b : Bool} {a : Angle} {x : Site}
    (m : x ∈ (arm f e b a).map Prod.fst) :
    ∃ i, i ≤ 9 ∧ x = site e i ∧ (x = fromEnd e b ∨ 0 < i ∧ i < 9) := by
  rcases List.mem_cons.mp m with rfl | g
  · cases b
    · exact ⟨9, le_rfl, rfl, .inl rfl⟩
    · exact ⟨0, by decide, rfl, .inl rfl⟩
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp g
    unfold edgePath inner at hu
    obtain ⟨⟨i, _⟩, hi, rfl⟩ := List.mem_map.mp hu
    have bd : 0 < i ∧ i < 9 := by
      unfold row at hi
      split_ifs at hi <;> simp at hi <;> omega
    exact ⟨i, bd.2.le, rfl, .inr bd⟩

private theorem separate {f : Link → ℤ} {e g : Link} {b c : Bool} {a d : Angle}
    (ne : e ≠ g) (ns : fromEnd e b ≠ fromEnd g c) :
    ∀ x ∈ (arm f e b a).map Prod.fst, ∀ y ∈ (arm f g c d).map Prod.fst, x ≠ y := by
  rintro x hx _ hy rfl
  obtain ⟨i, bi, xi, h⟩ := arm_site hx
  obtain ⟨j, bj, xj, k⟩ := arm_site hy
  rcases h with h | h
  · rcases k with k | k
    · exact ns (h.symm.trans k)
    · exact ne (private_link k.1 k.2 bi (xj.symm.trans xi)).symm
  · exact ne (private_link h.1 h.2 bj (xi.symm.trans xj))

/-- A cell includes its four flanks and one mark at each of its two mixed corners. -/
@[expose] def cell (f : Link → ℤ) (x y : ℕ) : Record :=
  flank f (x, y, false) true + flank f (x + 1, y, true) true +
    flank f (x, y + 1, false) false + flank f (x, y, true) false +
    mark (x + 1, y, 0) + mark (x, y + 1, 0)

/-- A cell is tiled if every link has magnitude at most two and the cell has zero curl. -/
theorem cell_tile (f : Link → ℤ) (x y : ℕ) (bd : ∀ e, (f e).natAbs ≤ 2)
    (zero : curl f x y = 0) : Tiled (cell f x y) := by
  let s : Link := (x, y, false)
  let e : Link := (x + 1, y, true)
  let n : Link := (x, y + 1, false)
  let w : Link := (x, y, true)
  let l := arm f s true small ++ arm f e true mixed ++ arm f n false small ++ arm f w false mixed
  have nd : (l.map Prod.fst).Nodup := by
    simp only [l, List.map_append, List.nodup_append, simple_arm, true_and, List.mem_append,
      or_imp, forall_and]
    repeat' first | constructor | apply separate <;> simp [s, e, n, w, fromEnd, site, tail, tip]
  have cl : finish l false = false := by
    simp only [l, finish_append, arm, finish, turn, Bool.not_false, Bool.not_true, finish_path]
  have count : excess l = 2 := by
    simp only [l, excess_append, arm, excess, count_path f _ _ (bd _), Bool.false_eq_true,
      ↓reduceIte, s, e, n, w]
    unfold curl at zero
    omega
  have init := tile nd cl count
  have out : trace l false (start l default) =
      mark (x + 1, y, 0) + mark (x, y + 1, 0) + path f w false + path f n false +
        path f e true + path f s true := by
    have sl (i : Link) (d : Bool) (a : Angle) (v : Site) :
        start (arm f i d a) v = fromEnd i d := rfl
    have fl (i : Link) (d c : Bool) (a : Angle) (h : turn a c = d) :
        finish (arm f i d a) c = d := by rw [arm, finish, h, finish_path]
    simp only [l, start_append, sl, trace_append, finish_append, fl s true false small rfl,
      fl e true true mixed rfl, fl n false true small rfl]
    rw [arm_trace f s small true false rfl (fromEnd e true) rfl,
      arm_trace f e mixed true true rfl (fromEnd n false) rfl,
      arm_trace f n small false true rfl (fromEnd w false) rfl,
      arm_trace f w mixed false false rfl (fromEnd s true) rfl]
    change 0 + path f s true + (mark (x + 1, y, 0) + path f e true) + (0 + path f n false) +
      (mark (x, y + 1, 0) + path f w false) = _
    abel
  rw [out] at init
  have h := attach_path f s true _ init
  rw [add_right_comm] at h
  have i := attach_path f e true _ h
  rw [add_assoc _ (flank f s true), add_right_comm] at i
  have j := attach_path f n false _ i
  rw [add_assoc _ (flank f s true + flank f e true), add_right_comm] at j
  have k := attach_path f w false _ j
  unfold cell
  change Tiled (flank f s true + flank f e true + flank f n false + flank f w false + _ + _)
  convert k using 1
  abel

/-- A bare link has only the forward and reverse incidences of a single arc. -/
theorem flank_zero {f : Link → ℤ} {e : Link} (h : f e = 0) :
    flank f e true = side (tail e) (tip e) true ∧
    flank f e false = side (tip e) (tail e) false := by
  simp [flank, piece, bare, rail, step, h, site, high]

/-- Each link has a pair of opposite incidences along its initial arc. -/
theorem flank_start (f : Link → ℤ) (e : Link) : ∃ v,
    (tail e, v, true) ∈ (flank f e true).1 ∧ (v, tail e, false) ∈ (flank f e false).1 := by
  refine ⟨if (f e).natAbs = 1 ∨ (f e).natAbs = 2 then site e 1 else site e 9, ?_⟩
  unfold flank piece bare
  split_ifs <;> simp_all [step, side, show site e 0 = tail e by rfl]

/-- Extra indices used in each of the two nontrivial templates. -/
@[expose] def slots (w : ℕ) : List ℕ :=
  if w = 1 then [1, 2, 5, 6] else if w = 2 then [1, 2, 3, 4, 5, 6, 7, 8] else []

/-- The full pair of darts for a specified arc. -/
@[expose] def arc (e : Site × Site) : Record := pair e.1 e.2 true

/-- Both flanks together use both incidences of each template arc and two marks
at each of the private sites. -/
theorem flanks (f : Link → ℤ) (e : Link) (w : ℕ) (hw : (f e).natAbs = w) :
    flank f e true + flank f e false =
      ((template w).map (fun t => arc (site e t.1, site e t.2))).sum +
        ((slots w).map (fun i => both (site e i))).sum := by
  simp only [flank, hw, piece, high, ↓reduceIte, Bool.false_eq_true, decide_eq_true_eq]
  by_cases h : f e < 0
  · simp only [h, not_le.mpr h, ↓reduceIte]
    unfold bare rail template slots
    split_ifs <;> simp [step, pair, arc] <;> abel
  · simp only [h, not_lt.mp h, ↓reduceIte]
    unfold bare rail template slots
    split_ifs <;> simp [step, pair, arc] <;> abel

end MetaMathlibExt.Complexity.NPComplete.UpwardPlanarityTesting.Grid.Patch

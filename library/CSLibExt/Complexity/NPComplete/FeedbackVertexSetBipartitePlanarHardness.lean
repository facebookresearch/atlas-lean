/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanarDefs
public import CSLibExt.Complexity.NPComplete.FeedbackVertexSetPlanarDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.DominatingSetPartialGrid.PadDense
import CSLibExt.Computability.Complexity.CookLevin.Hardness
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Data.Finset.Preimage
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# SAT reduces to planar bipartite feedback vertex set

Use the padded incidence matrix of dense SAT. A row carries the disjunction of its literals
from left to right. A column carries one literal's truth value down the matrix. At each
crossing two triangles and four pairs force a vertex cover to spend at least eight vertices.
With exactly eight it must leave a corner uncovered. The corner constrains both signals,
allowing the horizontal signal to start only at a true literal of this clause.

Replace every cover edge by two paths of length two. This makes the graph bipartite, and
hitting the resulting squares costs exactly as much as covering the original edges. We
check the drawing of the expanded graph, including the edges between neighboring cells.

The square argument follows the proof in this directory's
`FeedbackVertexSetBipartiteSatDecPolyManyOneRedFeedbackVertexSetBipartite` module.
The bit lookup proof follows `CSLibExt.Computability.Complexity.MAJSATPPComplete`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanar

open FeedbackVertexSet BitstringEncoding ComplexityTheory
open Cslib.Complexity Cslib.Complexity.DenseSAT Cslib.Complexity.PolynomialEncoding
open DominatingSetPartialGrid.Construction (paddedBits getD_paddedBits length_padClause)
open DominatingSetPartialGrid.PadDense

private abbrev Bits := List Bool
private abbrev Link := ℕ × ℕ × ℕ
private abbrev Edge := ℕ × ℕ

-- Slots 0,1,3,4 are NW, NE, SW, SE. The north, south, west and east ports are 6,8,10,12.
-- A link (t,u,v) joins u to v via auxiliary slots t and t+1. A second endpoint in
-- [16,32) names a slot in the cell to the right; [32,48) names one in the cell below.
private def core : List Link :=
  [(16, 0, 1), (18, 0, 2), (20, 1, 2), (22, 3, 4), (24, 3, 5), (26, 4, 5),
   (28, 2, 5), (30, 6, 7), (32, 8, 9), (34, 10, 11), (36, 12, 13),
   (38, 0, 7), (40, 1, 7), (42, 3, 9), (44, 4, 9), (46, 0, 11), (48, 3, 11), (50, 4, 13)]

private def opt (b : Bool) (l : Link) : List Link := if b then [l] else []

-- A signal enters at an uncovered north or west port and exits at a covered south or
-- east port. Omitting link 52 lets the NE corner start the horizontal signal. Links 54
-- and 56 pin the row ends, 58 and 60 join cells, and 62 pairs opposite literals at the top.
private def links (w : ℕ) (b : Bits) (k : ℕ) : List Link :=
  core ++ opt (!(b.getD k false)) (52, 1, 13) ++ opt (decide (k % w = 0)) (54, 10, 14) ++
    opt (decide (k % w + 1 = w)) (56, 12, 15) ++ opt (decide (k % w + 1 < w)) (58, 12, 26) ++
    opt (decide (k + w < b.length)) (60, 8, 38) ++
    opt (decide (k + 1 < w) && decide (k % 2 = 0)) (62, 6, 22)

private def template : List Link :=
  core ++ [(52, 1, 13), (54, 10, 14), (56, 12, 15), (58, 12, 26), (60, 8, 38), (62, 6, 22)]

private def slot (k i : ℕ) := 64 * k + i
private def dest (w k v : ℕ) := if v < 16 then k else if v < 32 then k + 1 else k + w
private def target (w k v : ℕ) := slot (dest w k v) (v % 16)

private def square (w k : ℕ) (l : Link) : List Edge :=
  let u := slot k l.2.1
  let v := target w k l.2.2
  let t := slot k l.1
  [(u, t), (v, t), (u, t + 1), (v, t + 1)]

private def edges (w : ℕ) (b : Bits) : List Edge :=
  (List.range b.length).flatMap fun k => (links w b k).flatMap (square w k)

private def grid (w : ℕ) (b : Bits) : FeedbackVertexSetInstance :=
  (64 * b.length, edges w b, 8 * b.length)

variable {w k j : ℕ} {b : Bits} {l m : Link}

private theorem mem_links : l ∈ links w b k ↔
    l ∈ core ∨ b.getD k false = false ∧ l = (52, 1, 13) ∨
    k % w = 0 ∧ l = (54, 10, 14) ∨ k % w + 1 = w ∧ l = (56, 12, 15) ∨
    k % w + 1 < w ∧ l = (58, 12, 26) ∨ k + w < b.length ∧ l = (60, 8, 38) ∨
    (k + 1 < w ∧ k % 2 = 0) ∧ l = (62, 6, 22) := by
  have ho (x : Bool) (p : Link) : l ∈ opt x p ↔ x = true ∧ l = p := by cases x <;> simp [opt]
  simp [links, ho]

private theorem sub (w : ℕ) (b : Bits) (k : ℕ) : (links w b k).Sublist template := by
  have ho (x : Bool) (p : Link) : (opt x p).Sublist [p] := by cases x <;> simp [opt]
  exact ((((((List.Sublist.refl core).append (ho _ _)).append (ho _ _)).append
    (ho _ _)).append (ho _ _)).append (ho _ _)).append (ho _ _)

private theorem shape (hl : l ∈ template) :
    16 ≤ l.1 ∧ l.1 + 1 < 64 ∧ l.2.1 < 16 ∧ l.2.2 < 48 ∧
    (l.2.2 < 16 → l.2.1 ≠ l.2.2 % 16) := by
  exact (show ∀ t ∈ template, 16 ≤ t.1 ∧ t.1 + 1 < 64 ∧ t.2.1 < 16 ∧ t.2.2 < 48 ∧
    (t.2.2 < 16 → t.2.1 ≠ t.2.2 % 16) by decide) l hl

private theorem dest_ok (hw : 0 < w) (hn : b.length % w = 0) (hk : k < b.length)
    (hl : l ∈ links w b k) : dest w k l.2.2 < b.length ∧
      (16 ≤ l.2.2 → l.2.2 < 32 → k % w + 1 < w) := by
  have small : ∀ t ∈ core, t.2.2 < 16 := by decide
  have next (h : k % w + 1 < w) : k + 1 < b.length := by
    by_contra! he
    rw [show b.length = k + 1 by omega, Nat.add_mod, Nat.mod_eq_of_lt (show 1 < w by omega),
      Nat.mod_eq_of_lt h] at hn
    omega
  rcases mem_links.mp hl with h | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ |
      ⟨⟨h, he⟩, rfl⟩
  · simp [dest, small _ h, hk, (small _ h).not_ge]
  · simp [dest, hk]
  · simp [dest, hk]
  · simp [dest, hk]
  · exact ⟨next h, fun _ _ => h⟩
  · simp [dest, h]
  · have hr : k % w + 1 < w := by rw [Nat.mod_eq_of_lt (by omega : k < w)]; exact h
    exact ⟨next hr, fun _ _ => hr⟩

private abbrev Pt := ℤ × ℤ
private abbrev Stroke := Pt × Pt

-- Coordinates in a period of 400. Each pair after the first 16 points gives the two
-- bends of one square, in template order. All bends stay in the period of their source.
private def coords : List Pt :=
  [(140, 140), (260, 140), (200, 170), (140, 260), (260, 260), (200, 230),
   (200, 40), (200, 90), (200, 360), (200, 310), (40, 200), (90, 200),
   (360, 200), (310, 200), (50, 160), (350, 160),
   (200, 138), (200, 142), (172, 153), (168, 157), (232, 157), (228, 153),
   (200, 258), (200, 262), (168, 243), (172, 247), (228, 247), (232, 243),
   (202, 200), (198, 200), (202, 65), (198, 65), (198, 335), (202, 335),
   (65, 198), (65, 202), (335, 202), (335, 198), (168, 113), (172, 117),
   (228, 117), (232, 113), (172, 283), (168, 287), (232, 287), (228, 283),
   (117, 172), (113, 168), (113, 232), (117, 228), (283, 228), (287, 232),
   (287, 168), (283, 172), (43, 178), (47, 182), (353, 182), (357, 178),
   (396, 198), (396, 202), (202, 396), (198, 396), (396, 38), (396, 42)]

private def pt (i : ℕ) : Pt := coords.getD i (0, 0)
private def offset (v : ℕ) : Pt := if v < 16 then (0, 0) else if v < 32 then (400, 0) else (0, 400)

private def strokes : List Stroke := template.flatMap fun e =>
  let a := pt e.2.1
  let b := offset e.2.2 + pt (e.2.2 % 16)
  let c := pt e.1
  let d := pt (e.1 + 1)
  [(a, c), (b, c), (a, d), (b, d)]

private def det (a b p : Pt) := (b.1 - a.1) * (p.2 - a.2) - (b.2 - a.2) * (p.1 - a.1)

private def side (a b c d : Pt) : Bool :=
  decide (0 < det a b c * det a b d) ||
    ((c == a || c == b) && decide (det a b d ≠ 0)) ||
    ((d == a || d == b) && decide (det a b c ≠ 0))

private def gap (a b c d : Pt) : Bool :=
  decide (max a.1 b.1 < min c.1 d.1) || decide (max c.1 d.1 < min a.1 b.1) ||
  decide (max a.2 b.2 < min c.2 d.2) || decide (max c.2 d.2 < min a.2 b.2)

private def checkAt (t : Pt) := strokes.all fun e =>
  gap e.1 e.2 t (t + (600, 440)) || strokes.all fun f =>
    let c := t + f.1
    let d := t + f.2
    gap e.1 e.2 c d || (e.1 == c && e.2 == d) || side e.1 e.2 c d || side c d e.1 e.2

-- A stroke spans less than two periods in each direction. For the nine possible
-- neighboring translates, certify separation or a common endpoint by integer arithmetic.
private theorem check_near :
    ([-400, 0, 400] : List ℤ).all (fun x =>
      ([-400, 0, 400] : List ℤ).all fun y => checkAt (x, y)) = true := by decide +kernel

private abbrev Plane := ℝ × ℝ
private def place (o a : Pt) : Plane := (o.1 + (a.1 : ℝ), o.2 + (a.2 : ℝ))

private theorem flip {a b p : Plane} (h : p ∈ SimpleGraph.Segment a b) :
    p ∈ SimpleGraph.Segment b a := by
  obtain ⟨t, ht, ht', hx, hy⟩ := h
  refine ⟨1 - t, by linarith, by linarith, ?_, ?_⟩
  · rw [hx]; ring
  · rw [hy]; ring

private theorem coord_bound (o a b : ℤ) {s : ℝ} (hs : 0 ≤ s) (ht : s ≤ 1) :
    let x := (o : ℝ) + a + s * ((o + (b : ℝ)) - (o + (a : ℝ)))
    (o : ℝ) + min a b ≤ x ∧ x ≤ (o : ℝ) + max a b := by
  dsimp
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_right h]
    have h' : (a : ℝ) ≤ b := by exact_mod_cast h
    constructor <;> nlinarith
  · rw [min_eq_right h, max_eq_left h]
    have h' : (b : ℝ) ≤ a := by exact_mod_cast h
    constructor <;> nlinarith

private theorem no_gap {o a b c d : Pt} {p : Plane}
    (h : p ∈ SimpleGraph.Segment (place o a) (place o b))
    (h' : p ∈ SimpleGraph.Segment (place o c) (place o d)) : gap a b c d = false := by
  obtain ⟨s, hs, ht, hx, hy⟩ := h
  obtain ⟨t, hu, hv, hx', hy'⟩ := h'
  simp only [place] at hx hy hx' hy'
  have bounds (q : ℝ) (i j k l r : ℤ)
      (h₁ : q = (r : ℝ) + i + s * ((r + (j : ℝ)) - (r + (i : ℝ))))
      (h₂ : q = (r : ℝ) + k + t * ((r + (l : ℝ)) - (r + (k : ℝ)))) :
      min i j ≤ max k l ∧ min k l ≤ max i j := by
    have H := coord_bound r i j hs ht
    have H' := coord_bound r k l hu hv
    dsimp at H H'
    rw [← h₁] at H
    rw [← h₂] at H'
    exact ⟨by exact_mod_cast (add_le_add_iff_left (r : ℝ)).mp (H.1.trans H'.2),
      by exact_mod_cast (add_le_add_iff_left (r : ℝ)).mp (H'.1.trans H.2)⟩
  obtain ⟨A, B⟩ := bounds _ _ _ _ _ _ hx hx'
  obtain ⟨C, D⟩ := bounds _ _ _ _ _ _ hy hy'
  simp only [gap, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt]
  exact ⟨⟨⟨B, A⟩, D⟩, C⟩

private def Common (a b c d p : Plane) := (p = a ∨ p = b) ∧ (p = c ∨ p = d)

private theorem side_meet {o a b c d : Pt} {p : Plane}
    (h : p ∈ SimpleGraph.Segment (place o a) (place o b))
    (h' : p ∈ SimpleGraph.Segment (place o c) (place o d)) (hs : side a b c d) :
    Common (place o a) (place o b) (place o c) (place o d) p := by
  obtain ⟨s, _, _, hx, hy⟩ := h
  obtain ⟨t, ht, ht', hx', hy'⟩ := h'
  have he : (1 - t) * (det a b c : ℝ) + t * (det a b d : ℝ) = 0 := by
    have ex := hx'.symm.trans hx
    have ey := hy'.symm.trans hy
    simp only [place] at ex ey
    simp only [det, Int.cast_sub, Int.cast_mul]
    linear_combination ((a.2 : ℝ) - b.2) * ex + ((b.1 : ℝ) - a.1) * ey
  simp only [side, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hs
  rcases hs with (hpos | ⟨hc, hd⟩) | ⟨hd, hc⟩
  · have hpos' : 0 < (det a b c : ℝ) * det a b d := by exact_mod_cast hpos
    rcases mul_pos_iff.mp hpos' with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
      rcases ht.eq_or_lt with h₃ | h₃ <;> nlinarith
  · have hz : det a b c = 0 := by rcases hc with rfl | rfl <;> simp [det]; ring
    have hn : (det a b d : ℝ) ≠ 0 := by exact_mod_cast hd
    have ht0 : t = 0 := by simpa [hz, hn] using he
    have hp : p = place o c := Prod.ext (by simpa [ht0] using hx') (by simpa [ht0] using hy')
    exact ⟨hc.imp (fun e => hp.trans (congrArg _ e)) (fun e => hp.trans (congrArg _ e)), .inl hp⟩
  · have hz : det a b d = 0 := by rcases hd with rfl | rfl <;> simp [det]; ring
    have hn : (det a b c : ℝ) ≠ 0 := by exact_mod_cast hc
    have ht1 : 1 - t = 0 := by simpa [hz, hn] using he
    have ht2 : t = 1 := by linarith
    have hp : p = place o d := Prod.ext (by rw [hx', ht2]; ring) (by rw [hy', ht2]; ring)
    exact ⟨hd.imp (fun e => hp.trans (congrArg _ e)) (fun e => hp.trans (congrArg _ e)), .inr hp⟩

private def origin (w k : ℕ) : Pt := (400 * (k % w : ℕ), 400 * (k / w : ℕ))
private def draw (w x : ℕ) := place (origin w (x / 64)) (pt (x % 64))

private theorem draw_inj (w : ℕ) : Function.Injective (draw w) := by
  have bounds : ∀ i ∈ List.range 64, 0 ≤ (pt i).1 ∧ (pt i).1 < 400 ∧
      0 ≤ (pt i).2 ∧ (pt i).2 < 400 := by decide +kernel
  have uniq : ∀ i ∈ List.range 64, ∀ j ∈ List.range 64, pt i = pt j → i = j := by decide +kernel
  intro x y h
  have hx : x % 64 ∈ List.range 64 := List.mem_range.mpr (by omega)
  have hy : y % 64 ∈ List.range 64 := List.mem_range.mpr (by omega)
  have bx := bounds _ hx
  have by' := bounds _ hy
  simp only [draw, place, origin, Prod.mk.injEq, ← Int.cast_add, Int.cast_inj] at h
  have same : pt (x % 64) = pt (y % 64) := Prod.ext (by omega) (by omega)
  have := uniq _ hx _ hy same
  have div : x / 64 / w = y / 64 / w := by omega
  have := congrArg (w * ·) div
  have := Nat.div_add_mod (x / 64) w
  have := Nat.div_add_mod (y / 64) w
  omega

private theorem stroke_bounds {a b : Pt} (h : (a, b) ∈ strokes) :
    0 ≤ a.1 ∧ a.1 ≤ 600 ∧ 0 ≤ a.2 ∧ a.2 ≤ 440 ∧
    0 ≤ b.1 ∧ b.1 ≤ 600 ∧ 0 ≤ b.2 ∧ b.2 ≤ 440 := by
  exact (show ∀ e ∈ strokes, 0 ≤ e.1.1 ∧ e.1.1 ≤ 600 ∧ 0 ≤ e.1.2 ∧ e.1.2 ≤ 440 ∧
    0 ≤ e.2.1 ∧ e.2.1 ≤ 600 ∧ 0 ≤ e.2.2 ∧ e.2.2 ≤ 440 by decide +kernel) _ h

private theorem stroke_meet {a b c d : Pt} {p : Plane} (hab : (a, b) ∈ strokes)
    (hcd : (c, d) ∈ strokes)
    (h : p ∈ SimpleGraph.Segment (place (origin w k) a) (place (origin w k) b))
    (h' : p ∈ SimpleGraph.Segment (place (origin w j) c) (place (origin w j) d))
    (hne : ¬(place (origin w k) a = place (origin w j) c ∧
      place (origin w k) b = place (origin w j) d)) :
    Common (place (origin w k) a) (place (origin w k) b)
      (place (origin w j) c) (place (origin w j) d) p := by
  let t := origin w j - origin w k
  have translate (x : Pt) : place (origin w j) x = place (origin w k) (t + x) := by
    ext <;> simp [place, t] <;> ring
  rw [translate c, translate d] at h' hne ⊢
  have g := no_gap h h'
  have hb := stroke_bounds hab
  have hd := stroke_bounds hcd
  have gn := g
  simp only [gap, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt, Prod.fst_add,
    Prod.snd_add] at gn
  have box : gap a b t (t + (600, 440)) = false := by
    simp only [gap, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt, Prod.fst_add,
      Prod.snd_add]
    omega
  have hx : t.1 ∈ ([-400, 0, 400] : List ℤ) := by
    simp only [t, origin, Prod.fst_sub, Prod.snd_sub] at gn ⊢
    simp only [List.mem_cons, List.not_mem_nil]; omega
  have hy : t.2 ∈ ([-400, 0, 400] : List ℤ) := by
    simp only [t, origin, Prod.fst_sub, Prod.snd_sub] at gn ⊢
    simp only [List.mem_cons, List.not_mem_nil]; omega
  have ht : checkAt t = true := List.all_eq_true.mp (List.all_eq_true.mp check_near _ hx) _ hy
  have ge := List.all_eq_true.mp ht _ hab
  simp only [box, Bool.false_or] at ge
  have gf := List.all_eq_true.mp ge _ hcd
  simp only [g, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at gf
  rcases gf with (⟨rfl, rfl⟩ | hs) | hs
  · exact (hne ⟨rfl, rfl⟩).elim
  · exact side_meet h h' hs
  · exact And.symm (side_meet h' h hs)

private theorem draw_slot {i : ℕ} (w k : ℕ) (hi : i < 64) :
    draw w (slot k i) = place (origin w k) (pt i) := by
  simp [draw, slot, Nat.mul_add_div (by decide : 0 < 64),
    Nat.mod_eq_of_lt hi, Nat.div_eq_of_lt hi]

private theorem draw_target (hw : 0 < w) (hn : b.length % w = 0) (hk : k < b.length)
    (hl : l ∈ links w b k) : draw w (target w k l.2.2) =
      place (origin w k) (offset l.2.2 + pt (l.2.2 % 16)) := by
  rw [target, draw_slot _ _ (by omega)]
  have hr := (dest_ok hw hn hk hl).2
  have hoff : origin w (dest w k l.2.2) = origin w k + offset l.2.2 := by
    unfold dest offset
    split_ifs with h₁ h₂
    · simp [origin]
    · have hm := hr (by omega) h₂
      have he : k + 1 = w * (k / w) + (k % w + 1) := by rw [← Nat.add_assoc, Nat.div_add_mod]
      simp [origin, he, Nat.mul_add_div hw, Nat.mod_eq_of_lt hm,
        Nat.div_eq_of_lt hm, mul_add]
    · simp [origin, Nat.add_div_right _ hw, mul_add]
  rw [hoff]
  ext <;> simp [place, add_assoc]

private theorem mem_edges {e : Edge} : e ∈ edges w b ↔
    ∃ k < b.length, ∃ l ∈ links w b k, e ∈ square w k l := by
  simp [edges]

private theorem drawn (hw : 0 < w) (hn : b.length % w = 0) {x y : ℕ} (he : (x, y) ∈ edges w b) :
    ∃ k a c, (a, c) ∈ strokes ∧ draw w x = place (origin w k) a ∧
      draw w y = place (origin w k) c := by
  obtain ⟨k, hk, l, hl, h⟩ := mem_edges.mp he
  have ht := (sub w b k).subset hl
  obtain ⟨_, h₁, h₂, _⟩ := shape ht
  have hu := draw_slot w k (show l.2.1 < 64 by omega)
  have hv := draw_target hw hn hk hl
  have ha := draw_slot w k (show l.1 < 64 by omega)
  have hb := draw_slot w k h₁
  simp only [square, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨k, _, _, List.mem_flatMap.mpr ⟨l, ht, by simp⟩, hu, ha⟩
  · exact ⟨k, _, _, List.mem_flatMap.mpr ⟨l, ht, by simp⟩, hv, ha⟩
  · exact ⟨k, _, _, List.mem_flatMap.mpr ⟨l, ht, by simp⟩, hu, hb⟩
  · exact ⟨k, _, _, List.mem_flatMap.mpr ⟨l, ht, by simp⟩, hv, hb⟩

private theorem planar (hw : 0 < w) (hn : b.length % w = 0) : (Graph (grid w b)).IsPlanar := by
  let V := Fin (grid w b).1
  let f : V → Plane := fun i => draw w i.val
  have inj : Function.Injective f := (draw_inj w).comp Fin.val_injective
  refine Or.inr ⟨f, inj, fun _ _ h => inj.ne h.ne, ?_⟩
  have oriented (u v x y : V) (e : (u.val, v.val) ∈ edges w b) (e' : (x.val, y.val) ∈ edges w b)
      (ne : ({u, v} : Set V) ≠ {x, y}) (p : Plane) (hp : p ∈ SimpleGraph.Segment (f u) (f v))
      (hp' : p ∈ SimpleGraph.Segment (f x) (f y)) : Common (f u) (f v) (f x) (f y) p := by
    have hne : ¬(f u = f x ∧ f v = f y) := fun h => ne (by rw [inj h.1, inj h.2])
    obtain ⟨k, a, c, hac, hu, hv⟩ := drawn hw hn e
    obtain ⟨j, d, g, hdg, hx, hy⟩ := drawn hw hn e'
    simp only [f, hu, hv, hx, hy] at hne hp hp' ⊢
    exact stroke_meet hac hdg hp hp' hne
  intro u v x y h h' ne p hp
  obtain ⟨hp, hq⟩ := hp
  change Common (f u) (f v) (f x) (f y) p
  rcases h.2 with e | e <;> rcases h'.2 with e' | e'
  · exact oriented u v x y e e' ne p hp hq
  · have H := oriented u v y x e e' (by rwa [Set.pair_comm y x]) p hp (flip hq)
    exact ⟨H.1, H.2.symm⟩
  · have H := oriented v u x y e e' (by rwa [Set.pair_comm v u]) p (flip hp) hq
    exact ⟨H.1.symm, H.2⟩
  · have H := oriented v u y x e e' (by rwa [Set.pair_comm y x, Set.pair_comm v u]) p
      (flip hp) (flip hq)
    exact ⟨H.1.symm, H.2.symm⟩

private def Mid (k : ℕ) (l : Link) (z : ℕ) := z = slot k l.1 ∨ z = slot k l.1 + 1

private theorem incident {x z : ℕ} : (x, z) ∈ square w k l ↔
    (x = slot k l.2.1 ∨ x = target w k l.2.2) ∧ Mid k l z := by
  simp only [square, Mid, List.mem_cons, List.not_mem_nil, Prod.mk.injEq]
  tauto

private theorem mid_unique {z : ℕ} (hl : l ∈ template) (hm : m ∈ template)
    (hz : Mid k l z) (hz' : Mid j m z) : k = j ∧ l = m := by
  have sep : ∀ a ∈ template, ∀ c ∈ template, a.1 ≤ c.1 + 1 → c.1 ≤ a.1 + 1 → a = c := by
    decide +kernel
  have := shape hl
  have := shape hm
  unfold Mid slot at hz hz'
  exact ⟨by omega, sep _ hl _ hm (by omega) (by omega)⟩

private theorem ends_ne (hw : 0 < w) (ht : l ∈ template) :
    slot k l.2.1 ≠ target w k l.2.2 := by
  have hs := shape ht
  unfold target dest slot
  split_ifs <;> omega

private theorem sides (hw : 0 < w) (hn : b.length % w = 0) {x z : ℕ} (he : (x, z) ∈ edges w b) :
    x < 64 * b.length ∧ z < 64 * b.length ∧ x % 64 < 16 ∧ 16 ≤ z % 64 := by
  obtain ⟨k, hk, l, hl, hs⟩ := mem_edges.mp he
  have := shape ((sub w b k).subset hl)
  have := (dest_ok hw hn hk hl).1
  have := incident.mp hs
  unfold Mid target slot at this
  omega

private theorem formed (hw : 0 < w) (hn : b.length % w = 0) : WellFormed (grid w b) := by
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, planar hw hn⟩
  · change (edges w b).Nodup
    rw [edges, List.nodup_flatMap]
    refine ⟨?_, List.Pairwise.imp_of_mem ?_ List.nodup_range⟩
    · intro k _
      rw [List.nodup_flatMap]
      have nd : template.Nodup := by decide +kernel
      refine ⟨?_, List.Pairwise.imp_of_mem ?_ (nd.sublist (sub w b k))⟩
      · intro l hl
        have h := ends_ne (k := k) hw ((sub w b k).subset hl)
        simp [square, h, h.symm]
      · intro l m hl hm hne
        apply List.disjoint_left.mpr
        rintro ⟨x, z⟩ e e'
        exact hne (mid_unique ((sub w b k).subset hl) ((sub w b k).subset hm)
          (incident.mp e).2 (incident.mp e').2).2
    · intro k j _ _ hne
      apply List.disjoint_left.mpr
      rintro ⟨x, z⟩ e e'
      obtain ⟨l, hl, el⟩ := List.mem_flatMap.mp e
      obtain ⟨m, hm, em⟩ := List.mem_flatMap.mp e'
      exact hne (mid_unique ((sub w b k).subset hl) ((sub w b j).subset hm)
        (incident.mp el).2 (incident.mp em).2).1
  · rintro ⟨x, z⟩ e
    have hs := sides hw hn e
    change x < 64 * b.length ∧ z < 64 * b.length ∧ x ≠ z ∧ (z, x) ∉ edges w b
    exact ⟨hs.1, hs.2.1, by omega, fun h => hs.2.2.2.not_gt (sides hw hn h).2.2.1⟩
  · refine ⟨SimpleGraph.Coloring.mk (fun i => if i.val % 64 < 16 then 0 else 1) ?_⟩
    intro x y h
    rcases h.2 with e | e
    · have hs := (sides hw hn e).2.2
      rw [ite_eq_left hs.1, ite_eq_right hs.2.not_gt]; decide
    · have hs := (sides hw hn e).2.2
      rw [ite_eq_left hs.1, ite_eq_right hs.2.not_gt]; decide

private def Covers (w : ℕ) (b : Bits) (s : Finset ℕ) :=
  ∀ k < b.length, ∀ l ∈ links w b k, slot k l.2.1 ∈ s ∨ target w k l.2.2 ∈ s

-- Once every link is covered, each surviving bend is a leaf or isolated.
private theorem forest (hw : 0 < w) (hn : b.length % w = 0) {s : Finset ℕ}
    (hs : s.card ≤ 8 * b.length) (hc : Covers w b s) : FeedbackVertexSetFeasible (grid w b) := by
  let d := s.preimage (Fin.val : Fin (64 * b.length) → ℕ) Fin.val_injective.injOn
  refine ⟨d, ?_, ?_⟩
  · change d.card ≤ 8 * b.length
    unfold d
    rw [Finset.card_preimage]
    exact (Finset.card_filter_le _ _).trans hs
  let V := (↑dᶜ : Set (Fin (64 * b.length)))
  let G := (Graph (grid w b)).induce V
  have out (v : V) : v.val.val ∉ s := fun h =>
    Finset.mem_compl.mp v.property (Finset.mem_preimage.mpr h)
  have rev (u v : V) (hu : 16 ≤ u.val.val % 64) (h : G.Adj u v) :
      (v.val.val, u.val.val) ∈ edges w b :=
    h.2.resolve_left fun e => hu.not_gt (sides hw hn e).2.2.1
  have no (u : V) (hu : 16 ≤ u.val.val % 64) (p : G.Walk u u) (hp : p.IsCycle) : False := by
    obtain ⟨k, hk, l, hl, e⟩ := mem_edges.mp (rev _ _ hu (p.adj_snd hp.not_nil))
    obtain ⟨j, _, m, hm, e'⟩ := mem_edges.mp (rev _ _ hu (p.adj_penultimate hp.not_nil).symm)
    obtain ⟨he, hz⟩ := incident.mp e
    obtain ⟨he', hz'⟩ := incident.mp e'
    obtain ⟨rfl, rfl⟩ := mid_unique ((sub w b k).subset hl) ((sub w b j).subset hm) hz hz'
    apply hp.snd_ne_penultimate
    apply Subtype.ext
    apply Fin.ext
    have := out p.snd
    have := out p.penultimate
    have := hc k hk l hl
    grind
  change G.IsAcyclic
  intro u p hp
  by_cases hu : 16 ≤ u.val.val % 64
  · exact no u hu p hp
  have e := (p.adj_snd hp.not_nil).2.resolve_right fun h => hu (sides hw hn h).2.2.2
  exact no p.snd (sides hw hn e).2.2.2 _ (hp.rotate (p.getVert_mem_support _))

private def charge (x : ℕ) : ℕ :=
  if x % 64 < 16 then x else slot (x / 64) (template.getD ((x % 64 - 16) / 2) (0, 0, 0)).2.1

private theorem charge_mid {z : ℕ} (ht : l ∈ template) (hz : Mid k l z) :
    charge z = slot k l.2.1 := by
  have tab : ∀ e ∈ template, (template.getD ((e.1 - 16) / 2) (0, 0, 0)).2.1 = e.2.1 ∧
      (template.getD ((e.1 + 1 - 16) / 2) (0, 0, 0)).2.1 = e.2.1 := by decide +kernel
  have := shape ht
  unfold Mid slot at hz
  rw [charge, ite_eq_right (by omega), show z / 64 = k by omega]
  rcases hz with h | h
  · rw [show z % 64 = l.1 by omega, (tab _ ht).1]
  · rw [show z % 64 = l.1 + 1 by omega, (tab _ ht).2]

private theorem no_square {V : Type} {G : SimpleGraph V} (hg : G.IsAcyclic)
    {u v a c : V} (huv : u ≠ v) (hac : a ≠ c)
    (hua : G.Adj u a) (hva : G.Adj v a) (huc : G.Adj u c) (hvc : G.Adj v c) : False := by
  let p : G.Walk u u := .cons hua (.cons hva.symm (.cons hvc (.cons huc.symm .nil)))
  apply hg p
  rw [SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length]
  refine ⟨?_, by simp [p]⟩
  rw [SimpleGraph.Walk.isPath_def]
  change [a, v, c, u].Nodup
  simp [hva.ne.symm, hac, hua.ne.symm, hvc.ne, huv.symm, huc.ne.symm]

-- Charge a deleted bend to the first endpoint of its link. An uncovered link would
-- keep both endpoints and both bends, contradicting acyclicity.
private theorem extract (hw : 0 < w) (hn : b.length % w = 0)
    (hf : FeedbackVertexSetFeasible (grid w b)) :
    ∃ s : Finset ℕ, s.card ≤ 8 * b.length ∧ Covers w b s := by
  obtain ⟨d, hd, hg⟩ := hf
  let s := d.image fun i => charge i.val
  refine ⟨s, Finset.card_image_le.trans hd, ?_⟩
  intro k hk l hl
  by_contra! H
  have ht := (sub w b k).subset hl
  have hu := ends_ne (k := k) hw ht
  obtain ⟨h₁, h₂, h₃, _⟩ := shape ht
  have hv := (dest_ok hw hn hk hl).1
  let V := (↑dᶜ : Set (Fin (grid w b).1))
  let keep (x : ℕ) (hx : x < 64 * b.length) (ho : charge x ∉ s) : V :=
    ⟨⟨x, hx⟩, Finset.mem_compl.mpr fun h => ho (Finset.mem_image.mpr ⟨_, h, rfl⟩)⟩
  have aux (z : ℕ) (hz : Mid k l z) : charge z ∉ s := (charge_mid ht hz).symm ▸ H.1
  let u := keep (slot k l.2.1) (by unfold slot; omega)
    (by rw [charge, ite_eq_left (by unfold slot; omega)]; exact H.1)
  let v := keep (target w k l.2.2) (by unfold target slot; omega)
    (by rw [charge, ite_eq_left (by unfold target slot; omega)]; exact H.2)
  let a := keep (slot k l.1) (by unfold slot; omega) (aux _ (.inl rfl))
  let c := keep (slot k l.1 + 1) (by unfold slot; omega) (aux _ (.inr rfl))
  have adj (i j : V) (hi : i.val.val = slot k l.2.1 ∨ i.val.val = target w k l.2.2)
      (hj : Mid k l j.val.val) : ((Graph (grid w b)).induce V).Adj i j := by
    have he : (i.val.val, j.val.val) ∈ edges w b :=
      mem_edges.mpr ⟨k, hk, l, hl, incident.mpr ⟨hi, hj⟩⟩
    have := sides hw hn he
    exact ⟨fun e => (show i.val.val ≠ j.val.val by omega) (congrArg Fin.val e), Or.inl he⟩
  exact no_square hg (u := u) (v := v) (a := a) (c := c)
    (fun e => hu (congrArg (fun i : V => i.val.val) e))
    (fun e => Nat.ne_of_lt (Nat.lt_succ_self _) (congrArg (fun i : V => i.val.val) e))
    (adj u a (.inl rfl) (.inl rfl)) (adj v a (.inr rfl) (.inl rfl))
    (adj u c (.inl rfl) (.inr rfl)) (adj v c (.inr rfl) (.inr rfl))

private def paid (s : Finset ℕ) (k i : ℕ) := if slot k i ∈ s then 1 else 0
private def cost (s : Finset ℕ) (k : ℕ) := ∑ i ∈ Finset.range 16, paid s k i

private theorem cost_bound (s : Finset ℕ) (n : ℕ) :
    ∑ k ∈ Finset.range n, cost s k ≤ s.card := by
  let block (k : ℕ) := ((Finset.range 16).filter fun i => slot k i ∈ s).image (slot k)
  have eq (k : ℕ) : (block k).card = cost s k := by
    have hi : Function.Injective (slot k) := by intro i j; simp [slot]
    unfold block
    rw [Finset.card_image_of_injective _ hi, Finset.card_filter]
    rfl
  have hd : (↑(Finset.range n) : Set ℕ).PairwiseDisjoint block := by
    intro k _ j _ h
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨r, hr, he⟩ := Finset.mem_image.mp hy
    have := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
    unfold slot at he
    omega
  have hs : (Finset.range n).biUnion block ⊆ s := by
    intro x hx
    obtain ⟨k, _, h⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨_, hi, rfl⟩ := Finset.mem_image.mp h
    exact (Finset.mem_filter.mp hi).2
  simpa only [Finset.card_biUnion hd, eq] using Finset.card_le_card hs

private theorem cost_eq (s : Finset ℕ) (k : ℕ) :
    let f := paid s k
    cost s k = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 +
      f 12 + f 13 + f 14 + f 15 := by
  simp [cost, Finset.sum_range_succ]

private theorem cell {s : Finset ℕ} (hc : Covers w b s) (hk : k < b.length) :
    8 ≤ cost s k ∧ (cost s k = 8 →
      slot k 14 ∉ s ∧ slot k 15 ∉ s ∧
      (slot k 8 ∈ s → slot k 6 ∉ s) ∧
      (slot k 12 ∈ s → slot k 10 ∉ s ∨ (slot k 6 ∉ s ∧ b.getD k false))) := by
  have hit (t u v : ℕ) (h : (t, u, v) ∈ links w b k) (hv : v < 16) :
      1 ≤ paid s k u + paid s k v := by
    have he : slot k u ∈ s ∨ slot k v ∈ s := by
      simpa only [target, dest, ite_eq_left hv, Nat.mod_eq_of_lt hv] using hc k hk _ h
    unfold paid
    rcases he with he | he <;> rw [ite_eq_left he] <;> omega
  have hits : ∀ l ∈ core, 1 ≤ paid s k l.2.1 + paid s k l.2.2 :=
    fun l hl => hit l.1 _ _ (mem_links.mpr (.inl hl)) (by
      exact (show ∀ a ∈ core, a.2.2 < 16 by decide) _ hl)
  simp only [core, List.forall_mem_cons] at hits
  have hcost := cost_eq s k
  have pay (i : ℕ) : slot k i ∈ s ↔ paid s k i = 1 := by simp [paid]
  have left : 2 ≤ paid s k 0 + paid s k 1 + paid s k 2 := by omega
  have right : 2 ≤ paid s k 3 + paid s k 4 + paid s k 5 := by omega
  refine ⟨by omega, fun he => ?_⟩
  simp only [pay]
  refine ⟨by omega, by omega, by omega, ?_⟩
  intro heast
  by_cases hw : paid s k 10 = 1
  · right
    refine ⟨by omega, ?_⟩
    by_contra h
    have hup := hit 52 1 13 (mem_links.mpr (.inr (.inl ⟨by simpa using h, rfl⟩))) (by decide)
    omega
  · exact .inl hw

private theorem tight {s : Finset ℕ} (hs : s.card ≤ 8 * b.length) (hc : Covers w b s)
    (hk : k < b.length) : cost s k = 8 := by
  have hle : ∀ j ∈ Finset.range b.length, 8 ≤ cost s j :=
    fun _ h => (cell hc (Finset.mem_range.mp h)).1
  have hsum := (cost_bound s b.length).trans hs
  have he : ∑ _ ∈ Finset.range b.length, 8 = ∑ j ∈ Finset.range b.length, cost s j := by
    apply le_antisymm (Finset.sum_le_sum hle)
    simpa [Nat.mul_comm] using hsum
  exact ((Finset.sum_eq_sum_iff_of_le hle).mp he k (Finset.mem_range.mpr hk)).symm

-- The two columns for each variable are mutually exclusive. Every row needs some
-- column whose signal is on and whose literal occurs in that row.
private def Satisfied (w : ℕ) (b : Bits) :=
  ∃ f : ℕ → Bool, (∀ i, i + 1 < w → i % 2 = 0 → f i = false ∨ f (i + 1) = false) ∧
    ∀ r, r * w < b.length → ∃ i < w, f i = true ∧ b.getD (r * w + i) false = true

private theorem row_end (hn : b.length % w = 0) {r i : ℕ}
    (hr : r * w < b.length) (hi : i < w) : r * w + i < b.length := by
  have h : b.length = b.length / w * w := by
    simpa only [hn, Nat.add_zero, Nat.mul_comm] using (Nat.div_add_mod b.length w).symm
  have hr' : r < b.length / w := by
    exact Nat.lt_of_mul_lt_mul_right (show r * w < b.length / w * w by rwa [← h])
  have := Nat.mul_le_mul_right w hr'
  rw [Nat.succ_mul, ← h] at this
  omega

private theorem read_signals (hw : 0 < w) (hn : b.length % w = 0) {s : Finset ℕ}
    (hs : s.card ≤ 8 * b.length) (hc : Covers w b s) : Satisfied w b := by
  let f (i : ℕ) := decide (slot i 6 ∉ s)
  have rules := fun k hk => (cell hc (k := k) hk).2 (tight hs hc hk)
  by_cases hb : 0 < b.length
  · refine ⟨f, ?_, ?_⟩
    · intro i hi he
      have hti : i < b.length := by
        simpa using row_end hn (r := 0) (by simpa using hb) (i := i) (by omega)
      have h := hc i hti (62, 6, 22) (mem_links.mpr (by tauto))
      simpa [f, target, dest] using h
    · intro r hr
      have north (r i : ℕ) (hk : r * w + i < b.length)
          (hu : slot (r * w + i) 6 ∉ s) : f i = true := by
        induction r with
        | zero => simpa [f] using hu
        | succ r ih =>
          rw [Nat.succ_mul, Nat.add_right_comm] at hk hu
          have hprev : r * w + i < b.length := by omega
          have h := hc _ hprev (60, 8, 38) (mem_links.mpr (by tauto))
          exact ih hprev ((rules _ hprev).2.2.1 (h.resolve_right hu))
      have east (i : ℕ) (hi : i < w) (he : slot (r * w + i) 12 ∈ s) :
          ∃ j < w, f j = true ∧ b.getD (r * w + j) false = true := by
        induction i with
        | zero =>
          have h0 := row_end hn hr hi
          rcases (rules _ h0).2.2.2 he with h | ⟨hv, hb⟩
          · have hpin := hc _ h0 (54, 10, 14) (mem_links.mpr (by
              have : (r * w + 0) % w = 0 := by simp
              tauto))
            exact (h (hpin.resolve_right (rules _ h0).1)).elim
          · exact ⟨0, hi, north _ _ h0 hv, hb⟩
        | succ i ih =>
          have hnxt := row_end hn hr hi
          rcases (rules _ hnxt).2.2.2 he with h | ⟨hv, hb⟩
          · have hp := row_end hn hr (show i < w by omega)
            have hh := hc _ hp (58, 12, 26) (mem_links.mpr (by
              have : (r * w + i) % w + 1 < w := by
                rw [Nat.mul_comm r, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : i < w)]
                exact hi
              tauto))
            exact ih (by omega) (hh.resolve_right h)
          · exact ⟨_, hi, north _ _ hnxt hv, hb⟩
      have hlast := row_end hn hr (show w - 1 < w by omega)
      have he := hc _ hlast (56, 12, 15) (mem_links.mpr (by
        have : (r * w + (w - 1)) % w + 1 = w := by
          rw [Nat.mul_comm r, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : w - 1 < w)]
          omega
        tauto))
      exact east (w - 1) (by omega) (he.resolve_right (rules _ hlast).2.1)
  · exact ⟨fun _ => false, fun _ _ _ => .inl rfl, fun _ h => by omega⟩

private def pick (v h flag : Bool) : List ℕ :=
  let corners := if v then (if h then [1, 2, 3, 4] else [0, 2, 3, 4])
    else (if h then [0, 1, 4, 5] else [0, 1, 3, 5])
  corners ++ [if v then 7 else 6, if v then 8 else 9, if h then 11 else 10,
    if h || (v && flag) then 12 else 13]

private theorem pick_spec (v h flag : Bool) :
    let p := pick v h flag
    p.length = 8 ∧ (∀ t ∈ core, t.2.1 ∈ p ∨ t.2.2 ∈ p) ∧
    (flag = false → 1 ∈ p ∨ 13 ∈ p) ∧ (v = false → 6 ∈ p) ∧ (v = true → 8 ∈ p) ∧
    (h = false → 10 ∈ p) ∧ (h = true ∨ v = true ∧ flag = true → 12 ∈ p) := by
  cases v <;> cases h <;> cases flag <;> decide +kernel

private theorem write_signals (hw : 0 < w) (hn : b.length % w = 0) (hf : Satisfied w b) :
    ∃ s : Finset ℕ, s.card ≤ 8 * b.length ∧ Covers w b s := by
  classical
  obtain ⟨f, excl, rows⟩ := hf
  let lit (k i : ℕ) := f i = true ∧ b.getD (k / w * w + i) false = true
  let prior (k : ℕ) := ∃ i < k % w, lit k i
  let p (k : ℕ) := pick (f (k % w)) (decide (prior k)) (b.getD k false)
  let block (k : ℕ) := ((p k).map (slot k)).toFinset
  let s := (Finset.range b.length).biUnion block
  have spec (k : ℕ) := pick_spec (f (k % w)) (decide (prior k)) (b.getD k false)
  have mem {k i : ℕ} (hk : k < b.length) (hi : i ∈ p k) : slot k i ∈ s :=
    Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hk,
      List.mem_toFinset.mpr (List.mem_map_of_mem hi)⟩
  have south {k : ℕ} (hk : k < b.length) (h : f (k % w) = true) : slot k 8 ∈ s :=
    mem hk ((spec k).2.2.2.2.1 h)
  have north {k : ℕ} (hk : k < b.length) (h : f (k % w) = false) : slot k 6 ∈ s :=
    mem hk ((spec k).2.2.2.1 h)
  have west {k : ℕ} (hk : k < b.length) (h : ¬prior k) : slot k 10 ∈ s :=
    mem hk ((spec k).2.2.2.2.2.1 (decide_eq_false h))
  have east {k i : ℕ} (hk : k < b.length) (hi : i ≤ k % w) (h : lit k i) : slot k 12 ∈ s := by
    apply mem hk
    apply (spec k).2.2.2.2.2.2
    rcases hi.eq_or_lt with rfl | hlt
    · right
      have row : k / w * w + k % w = k := by rw [Nat.mul_comm, Nat.div_add_mod]
      simpa only [lit, row] using h
    · exact .inl (decide_eq_true ⟨i, hlt, h⟩)
  refine ⟨s, ?_, ?_⟩
  · refine Finset.card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _ ∈ Finset.range b.length, 8 := Finset.sum_le_sum fun k _ => by
        exact (List.toFinset_card_le _).trans (by rw [List.length_map]; exact (spec k).1.le)
      _ = _ := by simp [Nat.mul_comm]
  intro k hk l hl
  have row : k / w * w + k % w = k := by rw [Nat.mul_comm, Nat.div_add_mod]
  have ht := (dest_ok hw hn hk hl).1
  rcases mem_links.mp hl with h | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ |
      ⟨⟨h, he⟩, rfl⟩
  · have hv := (show ∀ t ∈ core, t.2.2 < 16 by decide) _ h
    rw [target, dest, ite_eq_left hv, Nat.mod_eq_of_lt hv]
    exact ((spec k).2.1 _ h).imp (mem hk) (mem hk)
  · exact ((spec k).2.2.1 h).imp (mem hk) (mem hk)
  · exact .inl (west hk (by simp [prior, h]))
  · obtain ⟨i, hi, hlit⟩ := rows (k / w) (by omega)
    exact .inl (east hk (by omega : i ≤ k % w) hlit)
  · change slot k 12 ∈ s ∨ slot (k + 1) 10 ∈ s
    by_cases hp : prior (k + 1)
    · obtain ⟨i, hi, hi'⟩ := hp
      have he : k + 1 = w * (k / w) + (k % w + 1) := by rw [← Nat.add_assoc, Nat.div_add_mod]
      rw [he, Nat.mul_add_mod, Nat.mod_eq_of_lt h] at hi
      unfold lit at hi'
      rw [he, Nat.mul_add_div hw, Nat.div_eq_of_lt h, Nat.add_zero] at hi'
      exact .inl (east hk (by omega : i ≤ k % w) hi')
    · exact .inr (west ht hp)
  · cases hv : f (k % w) with
    | false => exact .inr (north h (by simpa [dest] using hv))
    | true => exact .inl (south hk hv)
  · exact (excl k h he).imp (fun e => north hk (by rwa [Nat.mod_eq_of_lt (by omega : k < w)]))
      (fun e => north ht (by change f ((k + 1) % w) = false; rwa [Nat.mod_eq_of_lt h]))

private theorem grid_correct (hw : 0 < w) (hn : b.length % w = 0) :
    feedbackVertexSetBipartitePlanarDec (bitEncode (grid w b)) = true ↔ Satisfied w b := by
  simp only [feedbackVertexSetBipartitePlanarDec, bitDecode_bitEncode, decide_eq_true_eq,
    and_iff_right (formed hw hn)]
  constructor
  · intro hf
    obtain ⟨s, hs, hc⟩ := extract hw hn hf
    exact read_signals hw hn hs hc
  · intro h
    obtain ⟨s, hs, hc⟩ := write_signals hw hn h
    exact forest hw hn hs hc

private theorem padded_length {φ : CNF} {n : ℕ} (hφ : ∀ c ∈ φ, c.length ≤ n) :
    (paddedBits n φ).length = φ.length * (2 * n) := by
  induction φ with
  | nil => simp [paddedBits]
  | cons c φ ih =>
    rw [paddedBits, List.flatMap_cons, List.length_append, length_padClause (hφ c (by simp)),
      List.length_cons, Nat.succ_mul φ.length, Nat.add_comm (2 * n)]
    exact congrArg (· + 2 * n) (ih fun d hd => hφ d (List.mem_cons_of_mem c hd))

private theorem dense_iff {φ : CNF} {n : ℕ} (hn : 0 < n) (hφ : ∀ c ∈ φ, c.length ≤ n) :
    Satisfied (2 * n) (paddedBits n φ) ↔ ∃ a, cnfSat φ a := by
  have row (r : ℕ) : r * (2 * n) < (paddedBits n φ).length ↔ r < φ.length := by
    rw [padded_length hφ, Nat.mul_lt_mul_right (by omega : 0 < 2 * n)]
  constructor
  · rintro ⟨f, excl, rows⟩
    refine ⟨List.ofFn (fun i : Fin n => f (2 * i.val)), fun c hc => ?_⟩
    obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hc
    obtain ⟨i, hi, hv, hb⟩ := rows r ((row r).mpr hr)
    refine ⟨i / 2, decide (i % 2 = 0), (getD_paddedBits hφ hr hi).mp hb, ?_⟩
    have hi' : i / 2 < n := by omega
    have he : f (2 * (i / 2)) = decide (i % 2 = 0) := by
      by_cases h : i % 2 = 0
      · rw [show 2 * (i / 2) = i by omega, hv]; simp [h]
      · have hx := excl (2 * (i / 2)) (by omega) (by omega)
        rw [show 2 * (i / 2) + 1 = i by omega, hv] at hx
        simpa [h] using hx
    simp [hi', he]
  · rintro ⟨a, ha⟩
    let f (i : ℕ) := decide (a[i / 2]? = some (decide (i % 2 = 0)))
    refine ⟨f, ?_, fun r hr => ?_⟩
    · intro i _ he
      simp [f, he, show (i + 1) / 2 = i / 2 by omega, show (i + 1) % 2 ≠ 0 by omega]
      grind
    · have hr' := (row r).mp hr
      obtain ⟨j, v, hj, hv⟩ := ha _ (List.getElem_mem hr')
      have hj' := (List.getElem?_eq_some_iff.mp hj).1.trans_le (hφ _ (List.getElem_mem hr'))
      let i := 2 * j + if v then 0 else 1
      have hi : i < 2 * n := by unfold i; split <;> omega
      have hd : i / 2 = j := by unfold i; split <;> omega
      have he : decide (i % 2 = 0) = v := by unfold i; cases v <;> simp
      refine ⟨i, hi, ?_, (getD_paddedBits hφ hr' hi).mpr ?_⟩
      · simp only [f, decide_eq_true_eq, hd, he, hv]
      · rwa [hd, he]

-- The padding machine writes the width and height in unary. Only the width and
-- the remaining incidence bits are needed. The empty formula has an empty header.
open StreamScan

private def field (front : Bool) : Bits → Bits :=
  scan (fun first bit => (first && bit,
    if first then (if front && bit then [bit] else []) else (if front then [] else [bit])))
    (fun _ => []) true

private theorem field_eq (n : ℕ) (bs : Bits) (front : Bool) :
    field front (List.replicate n true ++ false :: bs) =
      if front then List.replicate n true else bs := by
  induction n with
  | zero =>
    simp only [List.replicate_zero, List.nil_append, field, scan, Bool.and_false, ite_true,
      Bool.false_eq_true, ite_false, List.nil_append]
    induction bs with
    | nil => cases front <;> rfl
    | cons a bs ih => rw [scan, Bool.false_and, ih]; cases front <;> rfl
  | succ n ih =>
    cases front <;> simpa [field, List.replicate_succ, scan] using ih

private def emit (bs : Bits) : FeedbackVertexSetInstance :=
  let n := (field true bs).length
  grid (if decide (n = 0) then 2 else 2 * n) (field false (field false bs))

private theorem agreement (x : Bits) :
    WellFormed (emit (padDense x)) ∧ (emit (padDense x)).1 = 8 * (emit (padDense x)).2.2 ∧
      denseSatDec x = feedbackVertexSetBipartitePlanarDec (bitEncode (emit (padDense x))) := by
  classical
  rw [Bool.eq_iff_iff, denseSatDec, decide_eq_true_eq, SAT]
  by_cases e : decodeCNF x = []
  · have h : emit (padDense x) = grid 2 [] := by simp only [padDense, e]; rfl
    rw [h, grid_correct (by decide) (by decide)]
    refine ⟨formed (by decide) (by decide), rfl, ?_⟩
    exact ⟨fun _ => ⟨fun _ => false, by simp⟩, fun _ => ⟨[], by simp [e, cnfSat]⟩⟩
  · obtain ⟨_, hn⟩ := decodeCNF_nonempty_length (w := x) (by simp [e])
    have hφ := decodeCNF_clause_length_le x
    have h : emit (padDense x) =
        grid (2 * (x.length / 2)) (paddedBits (x.length / 2) (decodeCNF x)) := by
      simp [emit, padDense, e, field_eq, hn.ne']
    rw [h]
    refine ⟨formed (by omega) (by rw [padded_length hφ]; simp), by simp [grid, ← Nat.mul_assoc], ?_⟩
    rw [grid_correct (by omega) (by rw [padded_length hφ]; simp), dense_iff hn hφ]

private theorem raw_get : PolyRaw (fun p : Bits × ℕ => p.1.getD p.2 false) := by
  have hh := PolyRaw.of_bits (FrameLoop.polyHead polyId)
  refine (PolyRaw.dropTakeOne.comp hh).congr fun ⟨r, i⟩ => ?_
  induction r generalizing i with
  | nil => simp
  | cons b r ih => cases i with
    | zero => rfl
    | succ i => exact ih i

private abbrev Cell := (ℕ × Bits) × ℕ

private theorem raw_links : PolyRaw (fun p : Cell => links p.1.1 p.1.2 p.2) := by
  have w : PolyRaw (fun p : Cell => p.1.1) := PolyRaw.fst.comp .fst
  have b : PolyRaw (fun p : Cell => p.1.2) := PolyRaw.fst.comp .snd
  have k : PolyRaw (fun p : Cell => p.2) := .snd
  have col : PolyRaw (fun p : Cell => p.2 % p.1.1) := (k.pair w).comp BinaryNatArith.natMod_raw
  have even : PolyRaw (fun p : Cell => p.2 % 2) :=
    (k.pair (.const 2)).comp BinaryNatArith.natMod_raw
  have flag := (b.pair k).comp raw_get
  have neg : PolyRaw (fun p : Cell => !(p.1.2.getD p.2 false)) :=
    .boolOp (fun a _ => !a) flag (.const false)
  have op (l : Link) {g : Cell → Bool} (hg : PolyRaw g) : PolyRaw (fun p => opt (g p) l) :=
    hg.ite (.const [l]) .nil
  unfold links
  exact ((((((PolyRaw.const core).append (op _ neg)).append
    (op _ ((col.pair (.const 0)).comp .natEq))).append
    (op _ (((col.comp .succ).pair w).comp .natEq))).append
    (op _ (((col.comp .succ).pair w).comp .natLt))).append
    (op _ (((k.natAdd w).pair (b.comp .length)).comp .natLt))).append
    (op _ (.boolOp Bool.and (((k.comp .succ).pair w).comp .natLt)
      ((even.pair (.const 0)).comp .natEq)))

private theorem raw_square : PolyRaw (fun p : Cell × Link => square p.1.1.1 p.1.2 p.2) := by
  have w : PolyRaw (fun p : Cell × Link => p.1.1.1) := PolyRaw.fst.comp (PolyRaw.fst.comp .fst)
  have k : PolyRaw (fun p : Cell × Link => p.1.2) := PolyRaw.fst.comp .snd
  have t : PolyRaw (fun p : Cell × Link => p.2.1) := PolyRaw.snd.comp .fst
  have u : PolyRaw (fun p : Cell × Link => p.2.2.1) := PolyRaw.snd.comp .snd_fst
  have v : PolyRaw (fun p : Cell × Link => p.2.2.2) := PolyRaw.snd.comp .snd_snd
  have d : PolyRaw (fun p : Cell × Link => dest p.1.1.1 p.1.2 p.2.2.2) := by
    refine (((v.pair (.const 16)).comp .natLt).ite k
      (((v.pair (.const 32)).comp .natLt).ite (k.comp .succ) (k.natAdd w))).congr ?_
    intro p
    simp [dest]
  have r : PolyRaw (fun p : Cell × Link => p.2.2.2 % 16) :=
    (v.pair (.const 16)).comp BinaryNatArith.natMod_raw
  have first := ((PolyRaw.const 64).natMul k).natAdd u
  have last := ((PolyRaw.const 64).natMul d).natAdd r
  have a := ((PolyRaw.const 64).natMul k).natAdd t
  have c := a.comp PolyRaw.succ
  exact .cons (first.pair a) (.cons (last.pair a) (.cons (first.pair c) (.singleton (last.pair c))))

private theorem raw_grid : PolyRaw (fun p : ℕ × Bits => grid p.1 p.2) := by
  have b : PolyRaw (fun p : ℕ × Bits => p.2) := .snd
  have es : PolyRaw (fun p : ℕ × Bits => edges p.1 p.2) := by
    apply PolyRaw.listFlatMap (b.comp .rangeLength)
    exact PolyRaw.listFlatMap raw_links raw_square
  have len := b.comp PolyRaw.length
  exact ((PolyRaw.const 64).natMul len).pair (es.pair ((PolyRaw.const 8).natMul len))

private theorem emit_poly : IsPolyTime emit := by
  have h (front : Bool) : PolyRaw (field front) := .of_bits (polyScan _ _ _)
  have n := (h true).comp PolyRaw.length
  have w := ((n.pair (.const 0)).comp PolyRaw.natEq).ite (.const 2) ((PolyRaw.const 2).natMul n)
  exact ((w.pair ((h false).comp (h false))).comp raw_grid).isPolyTime

/-- SAT reduces in polynomial time to planar bipartite FEEDBACK VERTEX SET by a map to
instances that are well formed even on no-instances. The number of vertices is eight times
the budget, allowing the empty graph with budget zero.

Source: derived here from the grid construction. -/
public theorem exists_satDec_reduction_wellFormed :
    ∃ f : List Bool → FeedbackVertexSetInstance, IsPolyTime f ∧ ∀ x,
      WellFormed (f x) ∧ (f x).1 = 8 * (f x).2.2 ∧
      Cslib.CookLevin.satDec x = feedbackVertexSetBipartitePlanarDec (bitEncode (f x)) := by
  obtain ⟨g, hg, hg'⟩ := Cslib.Complexity.CookLevin.Hardness.denseSatDec_npHard _
    SatVerifier.Machine.satDec_mem_NP
  refine ⟨fun x => emit (padDense (g x)), (hg.comp isPolyTime_padDense).comp emit_poly, fun x => ?_⟩
  rw [hg']
  exact agreement (g x)

/-- **SAT reduces to FEEDBACK VERTEX SET on planar bipartite graphs.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT7]; Takaoka, Tayu and Ueno
(2013), Theorem 2. -/
public theorem satDec_polyManyOneRed_feedbackVertexSetBipartitePlanar :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec feedbackVertexSetBipartitePlanarDec := by
  obtain ⟨f, hf, h⟩ := exists_satDec_reduction_wellFormed
  exact ⟨fun x => bitEncode (f x),
    hf.comp MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode, fun x => (h x).2.2⟩

end MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanar

/-! ## The planar problem with a positive budget

Each cell contributes eight units of budget and 64 vertices. Only the empty grid needs
changing: replace it by one isolated vertex with budget one. The equivalence below is for
outputs of the grid construction, not arbitrary instances with zero budget.
-/

namespace MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetPlanar

open BitstringEncoding FeedbackVertexSetBipartitePlanar
open FeedbackVertexSet (FeedbackVertexSetInstance FeedbackVertexSetFeasible Graph)
open Cslib.Complexity Cslib.Complexity.DenseSAT Cslib.Complexity.PolynomialEncoding
open DominatingSetPartialGrid.Construction (paddedBits)
open DominatingSetPartialGrid.PadDense

private def positiveBudget (i : FeedbackVertexSetInstance) : FeedbackVertexSetInstance :=
  if decide (i.2.2 = 0) then (1, [], 1) else i

private theorem positiveBudget_grid {w : ℕ} {b : List Bool} (hw : 0 < w)
    (hn : b.length % w = 0) :
    feedbackVertexSetBipartitePlanarDec (bitEncode (grid w b)) =
      feedbackVertexSetPlanarDec (bitEncode (positiveBudget (grid w b))) := by
  have hf := formed hw hn
  rw [Bool.eq_iff_iff]
  simp only [feedbackVertexSetBipartitePlanarDec, feedbackVertexSetPlanarDec, bitDecode_bitEncode,
    decide_eq_true_eq, and_iff_right hf]
  by_cases he : b = []
  · subst b
    change FeedbackVertexSetFeasible (0, [], 0) ↔
      WellFormed (1, [], 1) ∧ FeedbackVertexSetFeasible (1, [], 1)
    have hp : (Graph (1, [], 1)).IsPlanar := by
      refine .inr ⟨fun _ => (0, 0), Function.injective_of_subsingleton _, ?_, ?_⟩
      all_goals simp [Graph, Cslib.Complexity.Karp.edgeGraph]
    exact iff_of_true ⟨∅, by simp, .of_subsingleton⟩
      ⟨⟨by simp [FeedbackVertexSet.WellFormed], hp, by decide, le_rfl⟩, ∅, by simp,
        .of_subsingleton⟩
  · have hk : 0 < (grid w b).2.2 := Nat.mul_pos (by decide : 0 < 8) (List.length_pos_iff.mpr he)
    have hp : WellFormed (grid w b) :=
      ⟨hf.1.1, hf.2, hk, Nat.mul_le_mul_right b.length (by decide : 8 ≤ 64)⟩
    simp only [positiveBudget, decide_eq_true_eq, ite_eq_right hk.ne', and_iff_right hp]

/-- **SAT reduces to FEEDBACK VERTEX SET on planar graphs.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Speckenmeyer (1983, 1988), via planar graphs of maximum
degree 4, as recorded by Munaro (2017); ISGCI, class `gc_43`. -/
public theorem satDec_polyManyOneRed_feedbackVertexSetPlanar :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec feedbackVertexSetPlanarDec := by
  refine (Cslib.Complexity.CookLevin.Hardness.denseSatDec_npHard _
    SatVerifier.Machine.satDec_mem_NP).trans ?_
  have hpos : PolyRaw positiveBudget :=
    ((PolyRaw.snd_snd.pair (.const 0)).comp .natEq).ite (.const (1, [], 1)) .id
  refine ⟨fun x => bitEncode (positiveBudget (emit (padDense x))),
    ((isPolyTime_padDense.comp emit_poly).comp hpos.isPolyTime).comp
      MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode, fun x => ?_⟩
  have shape : ∃ (w : ℕ) (b : List Bool), 0 < w ∧ b.length % w = 0 ∧
      emit (padDense x) = grid w b := by
    by_cases e : decodeCNF x = []
    · exact ⟨2, [], by decide, by decide, by simp only [padDense, e]; rfl⟩
    obtain ⟨_, hn⟩ := decodeCNF_nonempty_length (w := x) (by simp [e])
    refine ⟨2 * (x.length / 2), paddedBits (x.length / 2) (decodeCNF x), by omega, ?_, ?_⟩
    · rw [padded_length (decodeCNF_clause_length_le x)]; simp
    · simp [emit, padDense, e, field_eq, hn.ne']
  obtain ⟨w, b, hw, hb, hg⟩ := shape
  simpa only [agreement, hg] using positiveBudget_grid hw hb

end MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetPlanar

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.BOneEPGRecognitionDefs
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Nodup

/-!
# B₁-EPG graph recognition belongs to NP

We prove `bOneEPGRecognition_mem_NP`. Each path has two perpendicular arms, either
of which may have length zero. Two collinear arms share a grid edge exactly when
their intervals overlap in positive length. Replacing coordinates by their ranks
preserves this test. The certificate lists only edge endpoints, so its size stays
polynomial even when the binary vertex count includes many isolated vertices.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.BOneEPGRecognition

open BkVPGRecognition (BkVPGInstance Graph GridAdj IsGridPath bends WellFormed)

section Helpers

private abbrev Point := ℕ × ℕ

private def axis (d : Bool) (p : Point) : ℕ := if d then p.2 else p.1

private def atPoint (d : Bool) (x y : ℕ) : Point := if d then (y, x) else (x, y)

private theorem axis_at (d : Bool) (x y : ℕ) : axis d (atPoint d x y) = x := by
  cases d <;> rfl

private theorem cross_at (d : Bool) (x y : ℕ) : axis (!d) (atPoint d x y) = y := by
  cases d <;> rfl

private theorem point_axes {d : Bool} {p q : Point}
    (h : axis d p = axis d q) (k : axis (!d) p = axis (!d) q) : p = q := by
  cases d <;> exact Prod.ext (by first | exact h | exact k) (by first | exact h | exact k)

private def Step (d s : Bool) (p q : Point) : Prop :=
  axis (!d) p = axis (!d) q ∧
    if s then axis d p + 1 = axis d q else axis d q + 1 = axis d p

private theorem step_grid {d s : Bool} {p q : Point} (h : Step d s p q) : GridAdj p q := by
  cases d <;> cases s <;> simp [Step, GridAdj, axis] at h ⊢ <;> tauto

private theorem grid_step {p q : Point} (h : GridAdj p q) : ∃ d s, Step d s p q := by
  rcases h with ⟨he, hs | hs⟩ | ⟨he, hs | hs⟩
  · exact ⟨true, true, he, hs⟩
  · exact ⟨true, false, he, hs⟩
  · exact ⟨false, true, he, hs⟩
  · exact ⟨false, false, he, hs⟩

private theorem step_direction {d s t : Bool} {p q r : Point}
    (h : Step d s p q) (k : Step d t q r) (hne : p ≠ r) : s = t := by
  have he := h.1.trans k.1
  cases s <;> cases t <;> first | rfl | apply False.elim
  all_goals
    apply hne
    apply point_axes (d := d) _ he
    simp [Step] at h k
    omega

private def turn (p q r : Point) : Bool := (p.2 == q.2) != (q.2 == r.2)

private theorem turn_eq {d e s t : Bool} {p q r : Point}
    (h : Step d s p q) (k : Step e t q r) : turn p q r = (d != e) := by
  have hs' {i j : Bool} {a b : Point} (hh : Step i j a b) :
      (a.2 == b.2) = !i := by
    cases i <;> cases j <;> simp [Step, axis] at hh ⊢ <;> omega
  rw [turn, hs' h, hs' k]
  cases d <;> cases e <;> rfl

private theorem bends_cons (p q r : Point) (l : List Point) :
    bends (p :: q :: r :: l) = (if turn p q r then 1 else 0) + bends (q :: r :: l) := by
  simp only [bends, List.tail_cons, List.zip_cons_cons, List.countP_cons]
  rw [Nat.add_comm]
  by_cases h : p.2 = q.2 <;> by_cases k : q.2 = r.2 <;> simp [turn, h, k]

-- A run starts at p, lists its subsequent points, and ends at q.
private inductive Run (d s : Bool) : Point → List Point → Point → Prop
  | nil (p) : Run d s p [] p
  | cons {p q r l} : Step d s p q → Run d s q l r → Run d s p (q :: l) r

private theorem run_points {d s : Bool} {p q : Point} {l : List Point}
    (h : Run d s p l q) :
    axis (!d) p = axis (!d) q ∧ (if s then axis d p ≤ axis d q else axis d q ≤ axis d p) ∧
      ∀ r ∈ l, axis (!d) r = axis (!d) p ∧
        if s then axis d p < axis d r ∧ axis d r ≤ axis d q
        else axis d q ≤ axis d r ∧ axis d r < axis d p := by
  induction h with
  | nil p => simp
  | @cons p q a l hstep hrun ih =>
    obtain ⟨he, hm, hi⟩ := ih
    refine ⟨hstep.1.trans he, ?_, ?_⟩
    · cases s <;> simp_all [Step] <;> omega
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact ⟨hstep.1.symm, by cases s <;> simp_all [Step] <;> omega⟩
      · obtain ⟨hf, hk⟩ := hi _ hr
        have hs := hstep.2
        exact ⟨hf.trans hstep.1.symm, by cases s <;> simp at hk hs ⊢ <;> omega⟩

private theorem run_exists (d s : Bool) (p q : Point)
    (he : axis (!d) p = axis (!d) q)
    (hm : if s then axis d p ≤ axis d q else axis d q ≤ axis d p) :
    ∃ l, Run d s p l q := by
  by_cases h : axis d p = axis d q
  · have hpq := point_axes h he
    subst q
    exact ⟨[], .nil _⟩
  let r := atPoint d (if s then axis d p + 1 else axis d p - 1) (axis (!d) p)
  have hr : Step d s p r := by
    refine ⟨(cross_at ..).symm, ?_⟩
    rw [axis_at]
    cases s <;> simp_all
    omega
  have hk : if s then axis d r ≤ axis d q else axis d q ≤ axis d r := by
    dsimp [r]
    rw [axis_at]
    cases s <;> simp_all <;> omega
  obtain ⟨l, hl⟩ := run_exists d s r q (hr.1.symm.trans he) hk
  exact ⟨r :: l, .cons hr hl⟩
termination_by if s then axis d q - axis d p else axis d p - axis d q
decreasing_by
  cases s <;> simp [axis_at] at hm ⊢ <;> omega

private theorem runs_chain {d s e t : Bool} {p a q : Point} {l r : List Point}
    (h : Run d s p l a) (k : Run e t a r q) :
    (p :: (l ++ r)).IsChain GridAdj := by
  induction h with
  | nil =>
    induction k with
    | nil => exact .singleton _
    | cons hs _ ih => exact .cons_cons (step_grid hs) ih
  | cons hs _ ih => exact .cons_cons (step_grid hs) (ih k)

private theorem runs_nodup {d s t : Bool} {p a q : Point} {l r : List Point}
    (h : Run d s p l a) (k : Run (!d) t a r q) : (p :: (l ++ r)).Nodup := by
  have single {e u : Bool} {b c : Point} {xs : List Point} (hx : Run e u b xs c) :
      (b :: xs).Nodup := by
    induction hx with
    | nil => simp
    | cons _ hx ih =>
      refine List.nodup_cons.mpr ⟨?_, ih⟩
      intro hm
      have := (run_points (Run.cons ‹_› hx)).2.2 _ hm
      cases u <;> simp at this
  change ((p :: l) ++ r).Nodup
  refine List.Nodup.append (single h) (List.nodup_cons.mp (single k)).2 ?_
  intro x hx hy
  have he : axis (!d) x = axis (!d) a := by
    rw [← (run_points h).1]
    rcases List.mem_cons.mp hx with rfl | hm
    · rfl
    · exact ((run_points h).2.2 _ hm).1
  have hn := ((run_points k).2.2 _ hy).2
  cases t <;> simp_all

private theorem run_turns {d s t : Bool} {p a q : Point} {l r : List Point}
    (h : Run d s p l a) (k : Run (!d) t a r q) : bends (p :: (l ++ r)) ≤ 1 := by
  have straight {e u : Bool} {x y : Point} {xs : List Point} (hx : Run e u x xs y) :
      bends (x :: xs) = 0 := by
    induction hx with
    | nil => rfl
    | cons hs hr ih =>
      cases hr with
      | nil => rfl
      | cons ht _ => simpa [bends_cons, turn_eq hs ht] using ih
  induction h with
  | nil => simp [straight k]
  | cons hs hr ih =>
    cases hr with
    | nil =>
      cases k with
      | nil => exact Nat.zero_le _
      | cons ht hk =>
        simp [bends_cons, turn_eq hs ht, straight (.cons ht hk)]
    | cons ht _ => simpa [bends_cons, turn_eq hs ht] using ih k

private theorem firstRun {d s : Bool} {p a : Point} {l r : List Point} {q : Point}
    (h : Run d s p l a) (hl : l ≠ []) (he : l ++ r = q :: (l ++ r).tail) :
    Step d s p q := by
  cases h with
  | nil => contradiction
  | cons hs _ => have hh := (List.cons.inj he).1; subst q; exact hs

private theorem decompose (p : Point) (l : List Point)
    (hn : (p :: l).Nodup) (hg : (p :: l).IsChain GridAdj) (hb : bends (p :: l) ≤ 1) :
    ∃ (d s t : Bool) (a q : Point) (xs ys : List Point),
      l = xs ++ ys ∧ Run d s p xs a ∧ Run (!d) t a ys q ∧
        (xs = [] → l = []) ∧ (ys ≠ [] → bends (p :: l) = 1) := by
  cases l with
  | nil => exact ⟨false, false, false, p, p, [], [], rfl, .nil _, .nil _, id, by simp⟩
  | cons b l =>
    have hpb : GridAdj p b := (List.isChain_cons_cons.mp hg).1
    obtain ⟨e, u, hstep⟩ := grid_step hpb
    cases l with
    | nil =>
      exact ⟨e, u, false, b, b, [b], [], rfl, .cons hstep (.nil _), .nil _, by simp, by simp⟩
    | cons c l =>
      have htail := List.isChain_cons_cons.mp hg
      have hbt : bends (b :: c :: l) ≤ 1 := by rw [bends_cons] at hb; omega
      obtain ⟨d, s, t, a, q, xs, ys, hxy, hrun, hlast, hx, hy⟩ :=
        decompose b (c :: l) (List.nodup_cons.mp hn).2 htail.2 hbt
      have hne : xs ≠ [] := by intro h; have := hx h; simp at this
      have hbc := firstRun hrun hne (by rw [← hxy]; rfl)
      by_cases hed : e = d
      · subst e
        have hpr : p ≠ c := fun he => (List.nodup_cons.mp hn).1 (by simp [he])
        have hut := step_direction hstep hbc hpr
        subst u
        refine ⟨d, s, t, a, q, b :: xs, ys, by simp [← hxy], .cons hstep hrun,
          hlast, by simp, fun h => ?_⟩
        simp [bends_cons, turn_eq hstep hbc, hy h]
      · have hturn : turn p b c = true := by simp [turn_eq hstep hbc, hed]
        have hzero : bends (b :: c :: l) = 0 := by rw [bends_cons, hturn] at hb; simp at hb; omega
        have hnil : ys = [] := by by_contra h; have := hy h; omega
        have he : (!e) = d := by cases e <;> cases d <;> simp_all
        refine ⟨e, u, s, b, a, [b], xs, ?_, .cons hstep (.nil _), he ▸ hrun,
          by simp, fun _ => by simp [bends_cons, hturn, hzero]⟩
        simpa [hnil] using congrArg (b :: ·) hxy
termination_by l.length

private def edges (p : Point) : List Point → List (Point × Point)
  | [] => []
  | q :: qs => (p, q) :: edges q qs

private theorem edges_zip (p : Point) (l : List Point) :
    edges p l = (p :: l).zip (p :: l).tail := by
  induction l generalizing p with
  | nil => rfl
  | cons q l ih => exact congrArg ((p, q) :: ·) (ih q)

private theorem edges_append {d s : Bool} {p a : Point} {l : List Point}
    (h : Run d s p l a) (r : List Point) :
    edges p (l ++ r) = edges p l ++ edges a r := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [edges, ih]

private def Between (a b k : ℕ) : Prop := min a b ≤ k ∧ k < max a b

private def UnitIn (d : Bool) (p q u v : Point) : Prop :=
  Step d true u v ∧ axis (!d) u = axis (!d) p ∧ Between (axis d p) (axis d q) (axis d u)

private theorem run_edges {d s : Bool} {p q u v : Point} {l : List Point}
    (h : Run d s p l q) :
    ((u, v) ∈ edges p l ∨ (v, u) ∈ edges p l) ↔ UnitIn d p q u v ∨ UnitIn d p q v u := by
  induction h with
  | nil => simp [edges, UnitIn, Between]
  | @cons p a q l hp ht ih =>
    have ha := (run_points ht).2.1
    have hx (u v : Point) : UnitIn d p q u v ↔
        (if s then u = p ∧ v = a else u = a ∧ v = p) ∨ UnitIn d a q u v := by
      have hline := hp.1
      have hmove := hp.2
      have hsplit (k : ℕ) : Between (axis d p) (axis d q) k ↔
          k = (if s then axis d p else axis d a) ∨ Between (axis d a) (axis d q) k := by
        cases s <;> simp [Between] at hmove ha ⊢ <;> omega
      simp only [UnitIn, hsplit, hline, and_or_left]
      apply or_congr_left
      cases s <;> simp only [Bool.false_eq_true, ↓reduceIte] at hmove ⊢
      · refine ⟨fun ⟨huv, hlu, hku⟩ => ⟨point_axes hku hlu, point_axes (d := d) ?_ ?_⟩, ?_⟩
        · have hsucc : axis d u + 1 = axis d v := huv.2
          omega
        · exact huv.1.symm.trans (hlu.trans hline.symm)
        · rintro ⟨rfl, rfl⟩
          exact ⟨⟨hline.symm, hmove⟩, rfl, rfl⟩
      · refine ⟨fun ⟨huv, hlu, hku⟩ => ⟨point_axes hku (hlu.trans hline.symm),
          point_axes ?_ (huv.1.symm.trans hlu)⟩, ?_⟩
        · have hsucc : axis d u + 1 = axis d v := huv.2
          omega
        · rintro ⟨rfl, rfl⟩
          exact ⟨⟨hline, hmove⟩, hline, rfl⟩
    simp only [hx, edges, List.mem_cons, Prod.mk.injEq]
    cases s <;> simp only [Bool.false_eq_true, ↓reduceIte] at * <;> tauto

private structure Shape where
  x : ℕ
  y : ℕ
  xEnd : ℕ
  yEnd : ℕ

private def Shape.corner (a : Shape) : Point := (a.x, a.y)

private def Shape.tip (a : Shape) (d : Bool) : Point :=
  if d then (a.x, a.yEnd) else (a.xEnd, a.y)

private def Shape.has (a : Shape) (d : Bool) (k z : ℕ) : Prop :=
  z = axis (!d) a.corner ∧ Between (axis d a.corner) (axis d (a.tip d)) k

private def Realizes (P : List Point) (a : Shape) : Prop :=
  ∀ u v, ((u, v) ∈ P.zip P.tail ∨ (v, u) ∈ P.zip P.tail) ↔
    ∃ d, (Step d true u v ∧ a.has d (axis d u) (axis (!d) u)) ∨
      (Step d true v u ∧ a.has d (axis d v) (axis (!d) v))

private theorem runs_realize {p a q : Point} {l r : List Point} {d s t : Bool}
    (h : Run d s p l a) (j : Run (!d) t a r q) :
    Realizes (p :: (l ++ r))
      ⟨a.1, a.2, if d then q.1 else p.1, if d then p.2 else q.2⟩ := by
  intro u v
  rw [← edges_zip, edges_append h]
  simp only [List.mem_append]
  rw [show ∀ A B C D : Prop, (A ∨ B) ∨ (C ∨ D) ↔ (A ∨ C) ∨ (B ∨ D) by
    intros; tauto]
  rw [run_edges h, run_edges j]
  have hh := (run_points h).1
  cases d <;> simp [axis] at hh <;>
    simp only [Bool.exists_bool, UnitIn, Shape.has, Shape.corner, Shape.tip, axis,
      Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hh,
      show ∀ m n k, Between m n k ↔ Between n m k from fun m n k => by
        simp only [Between, min_comm m n, max_comm m n]]
  exact or_comm

private theorem shape_of_path {P : List Point} (h : IsGridPath P) (hb : bends P ≤ 1) :
    ∃ a, Realizes P a := by
  cases P with
  | nil => exact (h.1 rfl).elim
  | cons p l =>
    obtain ⟨d, s, t, a, q, xs, ys, rfl, hs, ht, -, -⟩ := decompose p l h.2.1 h.2.2 hb
    exact ⟨_, runs_realize hs ht⟩

private theorem path_of_shape (a : Shape) :
    ∃ P, IsGridPath P ∧ bends P ≤ 1 ∧ Realizes P a := by
  obtain ⟨l, hl⟩ := run_exists false (decide (a.xEnd ≤ a.x)) (a.tip false) a.corner
    rfl (by simp [Shape.tip, Shape.corner, axis]; omega)
  obtain ⟨r, hr⟩ := run_exists true (decide (a.y ≤ a.yEnd)) a.corner (a.tip true)
    rfl (by simp [Shape.tip, Shape.corner, axis]; omega)
  exact ⟨_, ⟨by simp, runs_nodup hl hr, runs_chain hl hr⟩, run_turns hl hr,
    by simpa [Shape.tip, Shape.corner] using runs_realize hl hr⟩

private def Overlap (a b c d : ℕ) : Prop :=
  min a b < max a b ∧ min c d < max c d ∧ min a b < max c d ∧ min c d < max a b

private theorem overlap_iff (a b c d : ℕ) :
    Overlap a b c d ↔ ∃ k, Between a b k ∧ Between c d k := by
  refine ⟨fun h => ⟨max (min a b) (min c d), ?_⟩, ?_⟩
  · unfold Overlap at h
    unfold Between
    omega
  · rintro ⟨k, h, j⟩
    unfold Between at h j
    unfold Overlap
    omega

private def Touch (a b : Shape) : Prop :=
  (a.y = b.y ∧ Overlap a.x a.xEnd b.x b.xEnd) ∨
    (a.x = b.x ∧ Overlap a.y a.yEnd b.y b.yEnd)

private theorem canonical_step {d e : Bool} {u v : Point}
    (h : Step d true u v) (k : Step e true u v ∨ Step e true v u) : d = e := by
  cases d <;> cases e <;> simp_all [Step, axis]

private theorem step_not_flip {d : Bool} {u v : Point} (h : Step d true u v) :
    ¬ Step d true v u := by
  intro k
  have hh : axis d u + 1 = axis d v := h.2
  have hk : axis d v + 1 = axis d u := k.2
  omega

private theorem shares_iff {P Q : List Point} {a b : Shape} (ha : Realizes P a)
    (hb : Realizes Q b) : SharesGridEdge P Q ↔ Touch a b := by
  have H : SharesGridEdge P Q ↔ ∃ u v,
      ((u, v) ∈ P.zip P.tail ∨ (v, u) ∈ P.zip P.tail) ∧
      ((u, v) ∈ Q.zip Q.tail ∨ (v, u) ∈ Q.zip Q.tail) := by
    constructor
    · rintro ⟨u, v, hp, hq⟩
      exact ⟨u, v, .inl hp, hq⟩
    · rintro ⟨u, v, hp | hp, hq⟩
      · exact ⟨u, v, hp, hq⟩
      · exact ⟨v, u, hp, hq.symm⟩
  rw [H]
  unfold Realizes at ha hb
  simp only [ha, hb]
  have ht : Touch a b ↔ ∃ d k z, a.has d k z ∧ b.has d k z := by
    simp only [Touch, overlap_iff, Bool.exists_bool, Shape.has, Shape.tip, Shape.corner,
      Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, axis]
    constructor <;> rintro (⟨h, k, ha, hb⟩ | ⟨h, k, ha, hb⟩)
    · exact .inl ⟨k, a.y, ⟨rfl, ha⟩, h, hb⟩
    · exact .inr ⟨k, a.x, ⟨rfl, ha⟩, h, hb⟩
    · exact .inl ⟨ha.1.symm.trans hb.1, h, ha.2, hb.2⟩
    · exact .inr ⟨ha.1.symm.trans hb.1, h, ha.2, hb.2⟩
  rw [ht]
  constructor
  · rintro ⟨u, v, ⟨d, ⟨hd, ha⟩ | ⟨hd, ha⟩⟩, ⟨e, ⟨he, hb⟩ | ⟨he, hb⟩⟩⟩
    · have := canonical_step hd (.inl he)
      subst e
      exact ⟨d, _, _, ha, hb⟩
    · have := canonical_step hd (.inr he)
      subst e
      exact (step_not_flip hd he).elim
    · have := canonical_step hd (.inr he)
      subst e
      exact (step_not_flip hd he).elim
    · have := canonical_step hd (.inl he)
      subst e
      exact ⟨d, _, _, ha, hb⟩
  · rintro ⟨d, k, z, ha, hb⟩
    let u := atPoint d k z
    let v := atPoint d (k + 1) z
    have hstep : Step d true u v := by simp [Step, u, v, cross_at, axis_at]
    exact ⟨u, v, ⟨d, .inl ⟨hstep, by simpa [u, axis_at, cross_at] using ha⟩⟩,
      ⟨d, .inl ⟨hstep, by simpa [u, axis_at, cross_at] using hb⟩⟩⟩

/-! ### The certificate and its verifier -/

open BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open GraphColoring.Verification

private abbrev Bits := List Bool

private def join (a b c d : ℕ) : Bool :=
  decide (a < b) && decide (c < d) && decide (a < d) && decide (c < b)

private def overlapTest (a b c d : ℕ) : Bool :=
  join a b c d || join b a c d || join a b d c || join b a d c

private theorem overlapTest_iff (a b c d : ℕ) :
    overlapTest a b c d = true ↔ Overlap a b c d := by
  simp only [overlapTest, join, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Overlap]
  omega

private def touchTest (a b : Shape) : Bool :=
  (decide (a.y = b.y) && overlapTest a.x a.xEnd b.x b.xEnd) ||
    (decide (a.x = b.x) && overlapTest a.y a.yEnd b.y b.yEnd)

private theorem touchTest_iff (a b : Shape) : touchTest a b = true ↔ Touch a b := by
  simp [touchTest, Touch, overlapTest_iff]

private def label (r : Bits) : ℕ := decodeNat (firstFrame r)

private def shape (r : Bits) : Shape :=
  let a := afterFrame r
  let b := afterFrame a
  let c := afterFrame b
  ⟨decodeNat (firstFrame a), decodeNat (firstFrame b),
    decodeNat (firstFrame c), decodeNat (afterFrame c)⟩

private def record (v : ℕ) (a : Shape) : Bits :=
  delimit (encodeNat v) ++ (delimit (encodeNat a.x) ++ (delimit (encodeNat a.y) ++
    (delimit (encodeNat a.xEnd) ++ encodeNat a.yEnd)))

private theorem label_record (v : ℕ) (a : Shape) : label (record v a) = v := by
  simp [label, record, decode_encodeNat]

private theorem shape_record (v : ℕ) (a : Shape) : shape (record v a) = a := by
  cases a
  simp [shape, record, decode_encodeNat]

private def edgeMatches (c e : Bits) : Bool :=
  let u := decodeNat (firstFrame c)
  let v := decodeNat (afterFrame c)
  let a := decodeNat (firstFrame e)
  let b := decodeNat (afterFrame e)
  (decide (u = a) && decide (v = b)) || (decide (v = a) && decide (u = b))

private def compareRows (c s : Bits) : Bool :=
  let r := firstFrame c
  decide (label r = label s) ||
    (touchTest (shape r) (shape s) ==
      anyF edgeMatches (delimit (firstFrame r) ++ firstFrame s) (afterFrame c))

private def againstRows (c r : Bits) : Bool :=
  allF compareRows (delimit r ++ firstFrame c) (afterFrame c)

private def hasLabel (v r : Bits) : Bool := decide (decodeNat v = label r)

private def coversEdge (w e : Bits) : Bool :=
  anyF hasLabel (firstFrame e) w && anyF hasLabel (afterFrame e) w

private def checkTable (es w : Bits) : Bool :=
  allF (againstRows) (delimit es ++ w) w && allF coversEdge w es

-- Using each vertex as its own color makes the coloring check enforce exactly
-- the simple edge list conditions. The table then checks the geometry.
private def verify (q : Bits × Bits) : Bool :=
  let n := firstFrame q.1
  let es := afterFrame q.1
  (bitDecode (α := BkVPGInstance) q.1).isSome &&
    gcCheck (delimit n ++ (delimit es ++ n)) es && checkTable es q.2

private theorem graph_adj (i : BkVPGInstance) (u v : Fin i.1) :
    (Graph i).Adj u v ↔ u ≠ v ∧ ((u.val, v.val) ∈ i.2 ∨ (v.val, u.val) ∈ i.2) := by
  simp [Graph, Cslib.Complexity.Karp.edgeGraph]

-- Repeated labels are harmless because every pair of rows with distinct labels
-- is checked. This lets us include one row per endpoint occurrence.
private def Table (es : List (ℕ × ℕ)) (rs : List Bits) : Prop :=
  (∀ r ∈ rs, ∀ s ∈ rs, label r ≠ label s →
    (Touch (shape r) (shape s) ↔ (label r, label s) ∈ es ∨ (label s, label r) ∈ es)) ∧
  ∀ e ∈ es, (∃ r ∈ rs, e.1 = label r) ∧ (∃ s ∈ rs, e.2 = label s)

private theorem table_iff {E w : Bits} {es : List (ℕ × ℕ)} {rs : List Bits}
    (he : bitDecode E = some es) (hw : undelimitBlocks w = some rs) :
    checkTable E w = true ↔ Table es rs := by
  have hm (u v : Bits) :
      anyF edgeMatches (delimit u ++ v) E = true ↔
        (decodeNat u, decodeNat v) ∈ es ∨ (decodeNat v, decodeNat u) ∈ es := by
    rw [anyF_decode (Q := fun e =>
      decide (decodeNat u = e.1) && decide (decodeNat v = e.2) ||
        decide (decodeNat v = e.1) && decide (decodeNat u = e.2)) he]
    · simp only [List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨e, hm, h | h⟩
        · left
          rwa [h.1, h.2, Prod.mk.eta]
        · right
          rwa [h.1, h.2, Prod.mk.eta]
      · rintro (h | h)
        · exact ⟨_, h, .inl ⟨rfl, rfl⟩⟩
        · exact ⟨_, h, .inr ⟨rfl, rfl⟩⟩
    · intro b e hb
      obtain ⟨h₁, h₂⟩ := decode_pair_fields hb
      simp [edgeMatches, Option.some.inj h₁, Option.some.inj h₂]
  have hc : allF coversEdge w E =
      es.all (fun e => (rs.any fun r => decide (e.1 = label r)) &&
        rs.any fun r => decide (e.2 = label r)) := by
    refine allF_decode he fun b e hb => ?_
    obtain ⟨h₁, h₂⟩ := decode_pair_fields hb
    simp only [coversEdge, anyF, hw]
    unfold hasLabel
    rw [Option.some.inj h₁, Option.some.inj h₂]
  have hp (r s : Bits) : compareRows (delimit r ++ E) s = true ↔ label r ≠ label s →
      (Touch (shape r) (shape s) ↔ (label r, label s) ∈ es ∨ (label s, label r) ∈ es) := by
    simp only [compareRows, firstFrame_delimit, afterFrame_delimit, Bool.or_eq_true,
      decide_eq_true_eq, beq_iff_eq]
    rw [Bool.eq_iff_iff, touchTest_iff, hm]
    unfold label
    by_cases h : decodeNat (firstFrame r) = decodeNat (firstFrame s) <;> simp [h]
  rw [checkTable, hc]
  simp only [allF, hw, List.all_eq_true, againstRows, firstFrame_delimit, afterFrame_delimit,
    hp, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq, Table]

private theorem identity_wellFormed (n : ℕ) (es : List (ℕ × ℕ)) :
    ok n n es es = true ↔ WellFormed (n, es) := by
  refine ⟨fun h => (sound h).1, ?_⟩
  rintro ⟨hn, he⟩
  have hr := recs_map es id
  simp only [List.map_id_fun, id_eq] at hr
  simp only [ok, hr, Bool.and_eq_true, beq_self_eq_true, Bool.or_eq_true, beq_iff_eq,
    bne_iff_ne, List.all_eq_true, allPairs_iff, List.pairwise_map, true_and]
  refine ⟨⟨em _, ?_⟩, ?_⟩
  · intro r h
    obtain ⟨e, hm, rfl⟩ := List.mem_map.mp h
    obtain ⟨hu, hv, hn, -⟩ := he e hm
    exact (single_iff _ _ _).mpr ⟨hu, hv, hu, hv, hn, hn⟩
  · refine hn.imp_of_mem fun {e f} he' hf hne => (pairOk_iff _ _).mpr ?_
    exact ⟨fun h => hne (Prod.ext h.1 h.2),
      fun h => (he f hf).2.2.2 ((Prod.ext h.1 h.2 : e = (f.2, f.1)) ▸ he'), id, id, id, id⟩

private theorem verify_none {x w : Bits} (hx : bitDecode (α := BkVPGInstance) x = none) :
    verify (x, w) = false := by
  simp [verify, hx]

private theorem verify_iff {x w : Bits} {n : ℕ} {es : List (ℕ × ℕ)}
    (hx : bitDecode x = some (n, es)) :
    verify (x, w) = true ↔ WellFormed (n, es) ∧ checkTable (afterFrame x) w = true := by
  obtain ⟨hn, he⟩ := decode_pair_fields hx
  have hg : bitDecode (α := GraphColoring.GraphColoringInstance)
      (delimit (firstFrame x) ++ (delimit (afterFrame x) ++ firstFrame x)) = some (n, es, n) := by
    simp only [GraphColoring.GraphColoringInstance,
      Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit,
      Option.bind_some, hn, he, Option.map_some]
  simp only [verify, hx, Option.isSome_some, gcCheck, hg, he, Bool.true_and, Bool.and_eq_true,
    identity_wellFormed]

private theorem table_sound {n : ℕ} {es : List (ℕ × ℕ)} {rs : List Bits}
    (h : Table es rs) : BOneEPGRecognitionFeasible (n, es) := by
  classical
  let empty : Shape := ⟨0, 0, 0, 0⟩
  let a (v : Fin n) := if hv : ∃ r ∈ rs, v.val = label r then shape hv.choose else empty
  have ha (v : Fin n) : (∃ r ∈ rs, v.val = label r ∧ a v = shape r) ∨
      ((∀ r ∈ rs, v.val ≠ label r) ∧ a v = empty) := by
    unfold a
    split
    · rename_i hv
      exact .inl ⟨_, hv.choose_spec.1, hv.choose_spec.2, rfl⟩
    · rename_i hv
      exact .inr ⟨fun r hr he => hv ⟨r, hr, he⟩, rfl⟩
  choose P hp using fun v : Fin n => path_of_shape (a v)
  refine ⟨P, fun v => ⟨(hp v).1, (hp v).2.1⟩, fun u v huv => ?_⟩
  rw [graph_adj, shares_iff (hp u).2.2 (hp v).2.2, and_iff_right huv]
  have absent {k : ℕ} (hk : ∀ r ∈ rs, k ≠ label r) (j : ℕ) :
      ¬ ((k, j) ∈ es ∨ (j, k) ∈ es) := by
    rintro (he | he)
    · obtain ⟨r, hr, heq⟩ := (h.2 _ he).1
      exact hk r hr heq
    · obtain ⟨r, hr, heq⟩ := (h.2 _ he).2
      exact hk r hr heq
  rcases ha u with ⟨r, hr, hu, eu⟩ | ⟨hn, eu⟩
  · rcases ha v with ⟨s, hs, hv, ev⟩ | ⟨hn, ev⟩
    · rw [eu, ev, hu, hv]
      exact (h.1 r hr s hs (by rw [← hu, ← hv]; exact mt Fin.ext huv)).symm
    · rw [ev, or_comm]
      simp [absent hn u.val, Touch, Overlap, empty]
  · rw [eu]
    simp [absent hn v.val, Touch, Overlap, empty]

/-! ### Bounding the certificate -/

private def coords (a : Shape) : List ℕ := [a.x, a.y, a.xEnd, a.yEnd]

private def relabel (f : ℕ → ℕ) (a : Shape) : Shape :=
  ⟨f a.x, f a.y, f a.xEnd, f a.yEnd⟩

private theorem touch_relabel {S : Finset ℕ} {f : ℕ → ℕ}
    (hlt : ∀ x ∈ S, ∀ y ∈ S, f x < f y ↔ x < y) {a b : Shape}
    (ha : ∀ z ∈ coords a, z ∈ S) (hb : ∀ z ∈ coords b, z ∈ S) :
    Touch (relabel f a) (relabel f b) ↔ Touch a b := by
  have he (x y : ℕ) (hx : x ∈ S) (hy : y ∈ S) : f x = f y ↔ x = y := by
    have h₁ := hlt x hx y hy
    have h₂ := hlt y hy x hx
    omega
  have ho (w x y z : ℕ) (hw : w ∈ S) (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) :
      Overlap (f w) (f x) (f y) (f z) ↔ Overlap w x y z := by
    rw [← overlapTest_iff, ← overlapTest_iff]
    simp only [overlapTest, join, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      hlt _ hw _ hx, hlt _ hx _ hw, hlt _ hy _ hz, hlt _ hz _ hy,
      hlt _ hw _ hy, hlt _ hw _ hz, hlt _ hx _ hy, hlt _ hx _ hz,
      hlt _ hy _ hw, hlt _ hy _ hx, hlt _ hz _ hw, hlt _ hz _ hx]
  have ax := ha a.x (by simp [coords])
  have ay := ha a.y (by simp [coords])
  have axEnd := ha a.xEnd (by simp [coords])
  have ayEnd := ha a.yEnd (by simp [coords])
  have bx := hb b.x (by simp [coords])
  have by' := hb b.y (by simp [coords])
  have bxEnd := hb b.xEnd (by simp [coords])
  have byEnd := hb b.yEnd (by simp [coords])
  simp only [Touch, relabel, he _ _ ax bx, he _ _ ay by',
    ho _ _ _ _ ax axEnd bx bxEnd, ho _ _ _ _ ay ayEnd by' byEnd]

private theorem table_complete {x : Bits} {n : ℕ} {es : List (ℕ × ℕ)}
    (hx : bitDecode x = some (n, es)) (hw : WellFormed (n, es))
    (hf : BOneEPGRecognitionFeasible (n, es)) :
    ∃ rs, Table es rs ∧ (rs.map delimit).flatten.length ≤ 256 * (x.length + 1) ^ 2 := by
  classical
  obtain ⟨P, hp, hadj⟩ := hf
  choose A hA using fun v => shape_of_path (hp v).1 (hp v).2
  let a (v : ℕ) : Shape := if h : v < n then A ⟨v, h⟩ else ⟨0, 0, 0, 0⟩
  let vs := es.map Prod.fst ++ es.map Prod.snd
  let xs := vs.flatMap fun v => coords (a v)
  let S := xs.toFinset
  let f (z : ℕ) := S.sort.idxOf z
  let R (v : ℕ) := record v (relabel f (a v))
  have hv (v : ℕ) (h : v ∈ vs) : v < n := by
    rcases List.mem_append.mp h with h | h <;> obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
    · exact (hw.2 e he).1
    · exact (hw.2 e he).2.1
  have hm (v : ℕ) (h : v ∈ vs) : ∀ z ∈ coords (a v), z ∈ S :=
    fun z hz => List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨v, h, hz⟩)
  have rank {z : ℕ} (hz : z ∈ S) : f z = ((S.orderIsoOfFin rfl).symm ⟨z, hz⟩).val :=
    (Finset.orderIsoOfFin_symm_apply S rfl ⟨z, hz⟩).symm
  have hlt (u : ℕ) (hu : u ∈ S) (v : ℕ) (hv : v ∈ S) : f u < f v ↔ u < v := by
    rw [rank hu, rank hv]
    exact (S.orderIsoOfFin rfl).symm.lt_iff_lt
  refine ⟨vs.map R, ⟨?_, ?_⟩, ?_⟩
  · intro r hr s hs hne
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hr
    obtain ⟨v, hv', rfl⟩ := List.mem_map.mp hs
    simp only [R, label_record, shape_record] at hne ⊢
    rw [touch_relabel hlt (hm u hu) (hm v hv')]
    have ha' := hadj ⟨u, hv u hu⟩ ⟨v, hv v hv'⟩ (fun h => hne (congrArg Fin.val h))
    rw [graph_adj, and_iff_right (fun h => hne (congrArg Fin.val h)), shares_iff (hA _) (hA _)]
      at ha'
    simpa [a, hv u hu, hv v hv'] using ha'.symm
  · intro e he
    exact ⟨⟨R e.1, List.mem_map_of_mem (List.mem_append_left _ (List.mem_map_of_mem he)),
        (label_record ..).symm⟩,
      ⟨R e.2, List.mem_map_of_mem (List.mem_append_right _ (List.mem_map_of_mem he)),
        (label_record ..).symm⟩⟩
  · have hvs : vs.length ≤ 2 * x.length := by
      simp only [vs, List.length_append, List.length_map]
      have := decoded_snd_list_length_le hx
      omega
    have hsize : n.size ≤ x.length + 1 := by
      obtain ⟨b, c, hbc, hb, -⟩ := decoded_pair_parts hx
      have h := Cslib.Complexity.FramedCNF.length_normalizeNat_le b
      rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
        BinaryNatEncoding.length_encodeNat, show decodeNat b = n from Option.some.inj hb] at h
      rw [hbc, List.length_append, length_delimit]
      omega
    have hf (z : ℕ) : f z ≤ 8 * x.length := by
      calc
        f z ≤ S.sort.length := List.idxOf_le_length
        _ = S.card := Finset.length_sort _
        _ ≤ xs.length := List.toFinset_card_le _
        _ = 4 * vs.length := by
          simp [xs, coords, List.length_flatMap, List.map_const', Nat.mul_comm]
        _ ≤ 8 * x.length := by omega
    have hs (z : ℕ) : (f z).size ≤ 8 * x.length + 1 := by
      apply Nat.size_le.mpr
      exact (hf z).trans_lt ((Nat.lt_succ_self _).trans Nat.lt_two_pow_self)
    rw [List.length_flatten]
    refine (List.sum_le_length_nsmul _ (128 * (x.length + 1)) ?_).trans ?_
    · intro k hk
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hk
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hb
      obtain ⟨v, hv', rfl⟩ := List.mem_map.mp hr
      have hl := (Nat.size_le_size (hv v hv').le).trans hsize
      have h₁ := hs (a v).x
      have h₂ := hs (a v).y
      have h₃ := hs (a v).xEnd
      have h₄ := hs (a v).yEnd
      simp only [R, record, relabel, length_delimit, List.length_append,
        BinaryNatEncoding.length_encodeNat]
      omega
    · simp only [List.length_map, smul_eq_mul]
      exact (Nat.mul_le_mul_right _ hvs).trans (by nlinarith)

/-! ### Running time -/

private theorem polyJoin {a b c d : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b)
    (hc : IsPolyTime c) (hd : IsPolyTime d) :
    IsPolyTime fun x => join (decodeNat (a x)) (decodeNat (b x)) (decodeNat (c x))
      (decodeNat (d x)) :=
  combine Bool.and (combine Bool.and (combine Bool.and (polyNatLt ha hb) (polyNatLt hc hd))
    (polyNatLt ha hd)) (polyNatLt hc hb)

private theorem polyOverlap {a b c d : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b)
    (hc : IsPolyTime c) (hd : IsPolyTime d) :
    IsPolyTime fun x => overlapTest (decodeNat (a x)) (decodeNat (b x)) (decodeNat (c x))
      (decodeNat (d x)) :=
  combine Bool.or (combine Bool.or (combine Bool.or (polyJoin ha hb hc hd) (polyJoin hb ha hc hd))
    (polyJoin ha hb hd hc)) (polyJoin hb ha hd hc)

private theorem polyTouch {r s : Bits → Bits} (hr : IsPolyTime r) (hs : IsPolyTime s) :
    IsPolyTime fun x => touchTest (shape (r x)) (shape (s x)) := by
  have fields {g : Bits → Bits} (hg : IsPolyTime g) :=
    have a := hg.comp polyAfterFrame
    have b := a.comp polyAfterFrame
    have c := b.comp polyAfterFrame
    And.intro (a.comp polyFirstFrame) (And.intro (b.comp polyFirstFrame)
      (And.intro (c.comp polyFirstFrame) (c.comp polyAfterFrame)))
  obtain ⟨rx, ry, re, rf⟩ := fields hr
  obtain ⟨sx, sy, se, sf⟩ := fields hs
  exact combine Bool.or (combine Bool.and (polyNatEq ry sy) (polyOverlap rx re sx se))
    (combine Bool.and (polyNatEq rx sx) (polyOverlap ry rf sy sf))

private theorem polyMatches : IsPolyTime fun x => edgeMatches (firstFrame x) (afterFrame x) := by
  have a := polyFirstFrame
  have b := polyAfterFrame
  exact combine Bool.or (combine Bool.and (polyNatEq (a.comp a) (b.comp a))
    (polyNatEq (a.comp b) (b.comp b))) (combine Bool.and (polyNatEq (a.comp b) (b.comp a))
      (polyNatEq (a.comp a) (b.comp b)))

private theorem polyCompare : IsPolyTime fun x => compareRows (firstFrame x) (afterFrame x) := by
  have a := polyFirstFrame
  have b := polyAfterFrame
  have r := a.comp a
  have u := r.comp a
  have v := b.comp a
  exact combine Bool.or (polyNatEq u v) (combine (· == ·) (polyTouch r b)
    (polyAnyF polyMatches (polyPack u v) (a.comp b)))

private theorem polyAgainst : IsPolyTime fun x => againstRows (firstFrame x) (afterFrame x) := by
  have a := polyFirstFrame
  have b := polyAfterFrame
  exact polyAllF polyCompare (polyPack b (a.comp a)) (a.comp b)

private theorem polyCovers : IsPolyTime fun x => coversEdge (firstFrame x) (afterFrame x) := by
  have a := polyFirstFrame
  have b := polyAfterFrame
  have test : IsPolyTime fun x => hasLabel (firstFrame x) (afterFrame x) :=
    polyNatEq a (b.comp a)
  exact combine Bool.and (polyAnyF test (b.comp a) a) (polyAnyF test (b.comp b) a)

private theorem polyVerify : IsPolyTime verify := by
  have readBits : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := polyFirstFrame.comp readBits
  have w := polyAfterFrame.comp readBits
  have n := x.comp polyFirstFrame
  have es := x.comp polyAfterFrame
  have dec := polyDecodable_prod polyDecodable_nat
    (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
  have good := (polyPair (polyPack n (polyPack es n)) es).comp isPolyTime_gcCheck
  have table := combine Bool.and (polyAllF polyAgainst (polyPack es w) w) (polyAllF polyCovers w es)
  apply polyFromRaw (combine Bool.and (combine Bool.and (dec _ x) good) table)
  rintro ⟨i, c⟩
  rw [show bitEncode (i, c) = delimit (bitEncode i) ++ bitEncode c from rfl]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    verify, checkTable]

end Helpers

open BitstringEncoding Cslib.Complexity.PolynomialEncoding FrameLoop

/-- **`B₁`-EPG GRAPH RECOGNITION belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem bOneEPGRecognition_mem_NP :
    bOneEPGRecognitionDec ∈ Cslib.Complexity.NP
    := by
  refine ⟨Polynomial.C 256 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := BkVPGInstance) x with
  | none => simp [bOneEPGRecognitionDec, hx, verify_none hx]
  | some i =>
    obtain ⟨n, es⟩ := i
    simp only [bOneEPGRecognitionDec, hx, decide_eq_true_eq, verify_iff hx]
    have he := (decode_pair_fields hx).2
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨rs, ht, hb⟩ := table_complete hx hw hf
      exact ⟨(rs.map delimit).flatten, by simpa using hb, hw,
        (table_iff he (undelimitBlocks_flatten_delimit rs)).mpr ht⟩
    · rintro ⟨w, -, hw, ht⟩
      cases h : undelimitBlocks w with
      | none => simp [checkTable, allF, h] at ht
      | some rs => exact ⟨hw, table_sound ((table_iff he h).mp ht)⟩

end MetaMathlibExt.Complexity.NPComplete.BOneEPGRecognition

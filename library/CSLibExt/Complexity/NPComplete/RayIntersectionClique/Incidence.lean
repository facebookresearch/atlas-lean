/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RayIntersectionClique.Routing

/-!
# Splitting the incidences inside a tile

Reserve five consecutive positions for each site. An incident chord uses position zero, two,
or four. On each page earlier neighbors come before later ones, and each group has decreasing
opposite endpoint. The tables already list the lower chords by strictly increasing right
endpoint, so every right endpoint gets position zero. A site with two possible polarities
for its last incidence can reuse its position. The checks below verify both polarities.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.RayIntersectionClique.Book

open Grid

/-- An oriented chord on one of the two pages of the split spine. -/
structure Edge where
  high : Bool
  x : ℕ
  y : ℕ
  deriving DecidableEq

/-- The endpoints are strictly increasing, below `5 * v`, and at even offsets within their
sites. -/
def Bounded (v : ℕ) (e : Edge) : Prop :=
  e.x < e.y ∧ e.y < 5 * v ∧ e.x % 5 % 2 = 0 ∧ e.y % 5 % 2 = 0

/-- Two chords coincide, lie strictly apart, nest strictly, or have different pages and no
common endpoint. -/
def Apart (e f : Edge) : Prop :=
  e = f ∨ e.y < f.x ∨ f.y < e.x ∨ (e.x < f.x ∧ f.y < e.y) ∨ (f.x < e.x ∧ e.y < f.y) ∨
    (e.high ≠ f.high ∧ e.x ≠ f.x ∧ e.x ≠ f.y ∧ e.y ≠ f.x ∧ e.y ≠ f.y)

/-- Separation of the split positions of two chords is symmetric. -/
theorem Apart.symm {e f : Edge} (h : Apart e f) : Apart f e := by
  unfold Apart at *
  grind

/-- The endpoints of a chord after both sites are split, together with its activation code. -/
abbrev Marked := Edge × ℕ

/-- Left-endpoint ranks of the lower chords on an even row. -/
def evenRanks : List ℕ := [
  1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 1, 1, 1, 2, 2, 1, 1, 2, 2, 1, 1, 2, 2, 1, 1, 2, 2, 1, 0, 1, 1,
  1, 1, 2, 1, 2, 1, 1, 2, 1, 1, 2, 1, 1, 2, 1, 1, 1, 2, 1, 2, 1, 1, 2, 1, 2, 1, 1, 2, 1, 2, 1,
  1, 2, 1, 1, 2, 1, 1, 2, 1, 2, 1, 0, 1, 1, 2, 1, 1, 2, 1, 1, 1, 2, 1, 2, 1, 1, 2, 1, 2, 1, 2,
  1, 2, 2, 2, 2, 1, 2, 2, 2, 1, 2, 2, 1, 1, 2, 2, 1, 1, 2, 2, 1, 1, 2, 1, 1, 1, 2, 1, 1, 2, 2,
  1, 1, 2, 1, 1, 1, 1, 1, 2, 2, 2, 1, 2, 2, 2, 1, 1, 1, 1, 2, 1, 1, 2, 1, 1, 2, 2, 2, 1, 2, 2,
  2, 1, 1, 1, 1, 1, 2, 2, 2, 1, 2, 2, 1, 1, 1, 2, 2, 1, 1, 1, 2, 2, 1, 2, 2, 1, 1, 1, 2, 2, 1,
  1, 1, 2, 2, 2, 1, 1, 1, 2, 1, 1, 1, 2, 1, 1, 1, 2, 1, 1, 2, 1, 2, 1, 1, 1, 1, 1, 1, 1, 2, 1,
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 2, 2, 1, 1, 2, 2, 1, 1, 1, 2, 2, 2, 1, 1,
  1, 2, 2, 1, 1, 1, 2, 2, 2, 1, 1, 1, 2, 1, 2, 1, 2, 2, 1, 2, 2, 1, 1, 1, 2, 2, 1, 1, 1, 2, 1,
  1, 1, 2, 1, 1, 1, 1, 1, 1, 2, 1, 2, 1, 1, 1, 1, 1, 2, 2, 2, 1, 2, 2, 2, 1, 1, 1, 1, 1, 2, 2,
  2, 1, 2, 1, 1, 1, 2, 1, 1, 1, 1, 1, 2, 2, 1, 1, 2, 1, 1, 1, 1, 2, 1, 1, 2, 1, 1, 2, 2, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 2, 1, 1, 1, 1, 1, 2, 2, 2, 1,
  2, 2, 1, 1, 1, 2, 1, 2, 1, 1, 1, 2, 1, 1, 1, 2, 1, 1, 1, 2, 2, 1, 2, 2, 1, 1, 1, 2, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 0]

/-- Left-endpoint ranks of the lower chords on an odd row. -/
def oddRanks : List ℕ := [
  1, 1, 1, 1, 1, 2, 1, 1, 2, 1, 2, 1, 1, 2, 1, 2, 1, 1, 2, 1, 2, 1, 1, 2, 1, 1, 2, 1, 1, 2, 1,
  2, 1, 0, 1, 1, 2, 1, 1, 2, 1, 1, 1, 2, 1, 2, 1, 1, 2, 1, 2, 1, 2, 1, 2, 2, 2, 2, 1, 2, 2, 2,
  1, 2, 2, 1, 1, 2, 2, 1, 1, 2, 2, 1, 1, 2, 2, 1, 1, 2, 2, 2, 1, 1, 1, 2, 2, 1, 1, 2, 2, 1, 1,
  2, 2, 1, 1, 2, 2, 1, 0, 1, 1, 1, 1, 2, 1, 2, 1, 1, 2, 1, 1, 2, 1, 1, 1, 2, 2, 2, 1, 1, 1, 2,
  2, 1, 1, 1, 2, 2, 2, 1, 1, 1, 2, 2, 1, 1, 2, 2, 1, 1, 2, 2, 1, 1, 2, 2, 1, 1, 1, 2, 2, 2, 1,
  1, 1, 2, 2, 1, 1, 1, 2, 2, 2, 1, 1, 1, 2, 1, 2, 1, 2, 2, 1, 2, 2, 1, 1, 1, 2, 2, 1, 1, 1, 2,
  1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 2, 1, 2, 1, 1, 1, 1, 1, 2, 2, 2, 1, 2, 2, 2, 1, 1, 1, 1, 1, 2,
  2, 2, 1, 2, 1, 1, 1, 2, 1, 1, 1, 1, 1, 2, 2, 1, 1, 2, 1, 1, 1, 1, 2, 1, 1, 2, 1, 1, 2, 2, 1,
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 2, 1, 1, 1, 1, 1, 2, 2, 2,
  1, 2, 2, 2, 1, 1, 1, 1, 1, 2, 2, 1, 1, 2, 1, 1, 1, 1, 1, 2, 2, 2, 1, 2, 2, 2, 1, 1, 1, 1, 2,
  1, 1, 1, 1, 1, 2, 2, 2, 1, 2, 2, 1, 1, 1, 2, 1, 1, 1, 2, 1, 1, 1, 1, 2, 1, 1, 1, 2, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 1, 2, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 1, 2,
  2, 1, 1, 1, 2, 2, 1, 1, 1, 2, 1, 1, 1, 1, 2, 1, 2, 1, 1, 1, 1, 1, 2, 2, 1, 1, 2, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 0]

/-- Attach the lower right endpoints at rank zero and the upper endpoints at rank two.
Lower left ranks follow the incidence order, checked by `inside_apart`. -/
def diagram (o high : Bool) : List Marked :=
  if high then (localPage o true).map fun e => (⟨true, 5 * e.1 + 4, 5 * e.2.1 + 4⟩, 0)
  else (lower o).zipWith (fun e r => (⟨false, 5 * e.1 + 2 * r, 5 * e.2.1⟩, tag e.2.2))
    (if o then oddRanks else evenRanks)

/-- All active split chords internal to the tile, excluding the seam relay. -/
def inside (o high : Bool) (m : Mode) : List Edge :=
  ((diagram o high).filter fun d => on m d.2).map Prod.fst

private def erase (d : Marked) := (d.1.x / 5, d.1.y / 5, d.2)

private theorem erase_diagram (o high : Bool) :
    (diagram o high).map erase =
      (if high then localPage o true else lower o).map fun e =>
        (e.1, e.2.1, if high then 0 else tag e.2.2) := by
  cases o <;> cases high <;> decide +kernel

/-- Contracting each group of five gives exactly the original active tile chords. -/
theorem project (o high : Bool) (m : Mode) :
    (inside o high m).map (fun e => (e.x / 5, e.y / 5)) =
      (active o high m).map (fun e => (e.1, e.2.1)) := by
  have h := congrArg (fun ds => (ds.filter fun e : Chord => on m e.2.2).map
    (fun e => (e.1, e.2.1))) (erase_diagram o high)
  cases high <;> simpa [inside, active, List.filter_map, Function.comp_def, erase, on] using h

private def check (p : Bool) (d : Marked) : Bool :=
  let e := d.1
  e.high == p && e.x < e.y && e.y < 2345 && e.x % 5 % 2 == 0 && e.y % 5 % 2 == 0 &&
    (if p then 40 ≤ e.x && e.x % 5 == 4 && e.y % 5 == 4
    else (40 ≤ e.x || e.x % 5 < 4) && e.y % 5 == 0)

private theorem checks (o p : Bool) : (diagram o p).all (check p) = true := by
  cases o <;> cases p <;> decide +kernel

/-- An active internal chord lies on its indicated page. Its endpoints increase and lie at
even offsets within the first 469 sites. On the upper page both offsets are four and both
sites avoid the terminals. Lower right offsets are zero, and lower left offsets at terminals
are below four. -/
theorem inside_bounds {o p : Bool} {m : Mode} {e : Edge} (he : e ∈ inside o p m) :
    e.high = p ∧ Bounded 469 e ∧ (p → 40 ≤ e.x) ∧
      (¬p → (40 ≤ e.x ∨ e.x % 5 < 4) ∧ e.y % 5 = 0) ∧
      (p → e.x % 5 = 4 ∧ e.y % 5 = 4) := by
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp he
  have h := List.all_eq_true.mp (checks o p) d (List.mem_filter.mp hd).1
  cases p <;> simp [check, Bounded] at h ⊢ <;> grind

private def within (x : ℕ) : List Marked → Bool
  | [] => true
  | d :: ds => decide (d.1.y < x) || (decide (x < d.1.x) && within x ds)

private def below (y : ℕ) : List Marked → Bool
  | [] => true
  | f :: _ => decide (f.1.y < y)

private def nested : List Marked → Bool
  | [] => true
  | d :: ds => below d.1.y ds && within d.1.x ds && nested ds

private theorem nested_head {d : Marked} {ds : List Marked} (h : nested (d :: ds) = true) :
    ∀ f ∈ ds, f.1.y < d.1.y := by
  induction ds generalizing d with
  | nil => simp
  | cons e es ih =>
    rw [nested, below, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact h.1.1
    · exact lt_trans (ih h.2 f hf) h.1.1

private theorem within_head {x : ℕ} {ds : List Marked} (hn : nested ds = true)
    (h : within x ds = true) : ∀ f ∈ ds, f.1.y < x ∨ x < f.1.x := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    intro f hf
    rw [within, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
    rcases h with h | ⟨h, hs⟩
    · rcases List.mem_cons.mp hf with rfl | hf
      · exact Or.inl h
      · exact Or.inl (lt_trans (nested_head hn f hf) h)
    · rcases List.mem_cons.mp hf with rfl | hf
      · exact Or.inr h
      · rw [nested, Bool.and_eq_true] at hn
        exact ih hn.2 hs f hf

private theorem nested_apart {ds : List Marked} (hn : nested ds = true) :
    ∀ d ∈ ds, ∀ f ∈ ds, Apart d.1 f.1 := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    have hs := nested_head hn
    rw [nested, Bool.and_eq_true, Bool.and_eq_true] at hn
    have aux (f) (hf : f ∈ ds) : Apart d.1 f.1 := by
      have := within_head hn.2 hn.1.2 f hf
      have := hs f hf
      unfold Apart
      grind
    intro e he f hf
    rcases List.mem_cons.mp he with rfl | he' <;> rcases List.mem_cons.mp hf with rfl | hf'
    · exact Or.inl rfl
    · exact aux _ hf'
    · exact (aux _ he').symm
    · exact ih hn.2 _ he' _ hf'

private def possible (neg : Bool) (d : Marked) : Bool :=
  if d.2 = 1 then neg else if d.2 = 2 then !neg else true

private theorem nested_check (o p neg : Bool) :
    nested ((diagram o p).filter (possible neg)).reverse = true := by
  cases o <;> cases p <;> cases neg <;> decide +kernel

private def distinct (d f : Marked) : Bool := d.1.x != f.1.x && d.1.x != f.1.y

private theorem distinct_check (o : Bool) :
    ((diagram o false).filter fun d => d.1.x % 5 == 4).all
      (fun d => (diagram o true).all (distinct d)) = true := by
  cases o <;> decide +kernel

private theorem across {o : Bool} {m : Mode} {e f : Edge}
    (he : e ∈ inside o false m) (hf : f ∈ inside o true m) : Apart e f := by
  obtain ⟨hp, _, _, hl, _⟩ := inside_bounds he
  obtain ⟨hq, _, _, _, hr⟩ := inside_bounds hf
  have hy := (hl (by decide)).2
  have hx := hr rfl
  by_cases h : e.x % 5 = 4
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp he
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hf
    have hne := List.all_eq_true.mp (List.all_eq_true.mp (distinct_check o) d
      (List.mem_filter.mpr ⟨(List.mem_filter.mp hd).1, by simp [h]⟩)) a (List.mem_filter.mp ha).1
    simp only [distinct, Bool.and_eq_true, bne_iff_ne] at hne
    exact .inr (.inr (.inr (.inr (.inr ⟨by simp [hp, hq], hne.1, hne.2, by omega, by omega⟩))))
  · exact .inr (.inr (.inr (.inr (.inr
      ⟨by simp [hp, hq], by omega, by omega, by omega, by omega⟩))))

/-- Two active internal chords of the same tile satisfy `Apart`, including when they are on
different pages. -/
theorem inside_apart {o p q : Bool} {m : Mode} {e f : Edge}
    (he : e ∈ inside o p m) (hf : f ∈ inside o q m) : Apart e f := by
  by_cases h : p = q
  · subst q
    have mem {e} (h : e ∈ inside o p m) :
        ∃ d ∈ ((diagram o p).filter (possible m.neg)).reverse, d.1 = e := by
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp h
      obtain ⟨hd, ht⟩ := List.mem_filter.mp hd
      refine ⟨d, List.mem_reverse.mpr (List.mem_filter.mpr ⟨hd, ?_⟩), rfl⟩
      unfold possible
      split_ifs with h₁ h₂
      · simpa [h₁, on] using ht
      · simpa [h₂, on] using ht
      · rfl
    obtain ⟨d, hd, rfl⟩ := mem he
    obtain ⟨a, ha, rfl⟩ := mem hf
    exact nested_apart (nested_check o p m.neg) d hd a ha
  cases p <;> cases q
  · contradiction
  · exact across he hf
  · exact (across hf he).symm
  · contradiction

end MetaMathlibExt.Complexity.NPComplete.RayIntersectionClique.Book

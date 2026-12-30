/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.PartitionIntoPerfectMatchingsPlanarCubicHardness.Grid

/-!
# Color transport in the planar cubic matching construction

Opposite colors across a seam and a complementary pair in a cell preserve the signal.
In the vertical direction the signal is the bit at the base of the column. In a horizontal
span it is the bit at the left endpoint.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoPerfectMatchingsPlanarCubic.Triples

open PartitionIntoPerfectMatchings (PartitionIntoPerfectMatchingsFeasible)

variable {t : Triples} {x : ℕ → ℕ → Bool} {f : ℕ → Bool}

private def Boundary (t : Triples) (x : ℕ → ℕ → Bool) : Prop :=
  (∀ b < t.layout.size, (t.layout.shape b).Fits (x b)) ∧
  ∀ ⦃b i d j⦄, t.Seam b i d j → x d j = !(x b i)

private theorem exterior (h : t.layout.Balanced x) : t.Boundary x := by
  have across {b i d j} (e : t.Seam b i d j) : x d j = !(x b i) := by
    obtain ⟨_, hd, _, _, hj, _, ht, _, he⟩ := e.spec
    have hg : t.layout.shape d ≠ .clause := by
      have hl : t.count ≤ d := by cases e <;> unfold block <;> omega
      simp only [layout, not_lt_of_ge hl, ↓reduceIte]
      cases t.cell (t.row d) (t.col d) <;> decide
    have ho := Shape.force (h d hd) hg j hj ht
    rw [Layout.outside, he] at ho
    rw [ho, Bool.not_not]
  refine ⟨fun b hb => Shape.read (h b hb) ?_, fun _ _ _ _ e => across e⟩
  intro i hi ht
  obtain ⟨d, j, he | he⟩ := covered hb hi ht
  · rw [Layout.outside, he.spec.2.2.2.2.2.2.2.1]
    exact across he
  rw [Layout.outside, he.spec.2.2.2.2.2.2.2.2, across he, Bool.not_not]

private theorem interior (h : t.Boundary x) : ∃ z, t.layout.Balanced z := by
  have aux (b : ℕ) : ∃ z, b < t.layout.size →
      (∀ i < 12, (t.layout.shape b).terminal i → z i = x b i) ∧
        ∀ y, (t.layout.shape b).Opposite z y → (t.layout.shape b).Balanced z y := by
    by_cases hb : b < t.layout.size
    · obtain ⟨z, hz⟩ := Shape.extend (h.1 b hb)
      exact ⟨z, fun _ => hz⟩
    exact ⟨x b, fun h => (hb h).elim⟩
  choose z hz using aux
  refine ⟨z, fun b hb => (hz b hb).2 _ ?_⟩
  intro i hi ht
  rw [(hz b hb).1 i hi ht, Layout.outside]
  obtain ⟨d, j, he | he⟩ := covered hb hi ht
  · obtain ⟨_, hd, _, _, hj, _, ht', e, _⟩ := he.spec
    rw [e]
    exact ((hz d hd).1 j hj ht').trans (h.2 he)
  obtain ⟨hd, _, _, hj, _, ht', _, _, e⟩ := he.spec
  rw [e, h.2 he, Bool.not_not]
  exact (hz d hd).1 j hj ht'

private theorem recover (h : t.Boundary x) : ∃ f, t.routed f := by
  let f (c : ℕ) := x (c / 6) (tip (c % 6))
  have fits (r c) (hr : r < t.width) (hc : c < t.width) :
      (t.cell r c).shape.Fits (x (t.block r c)) := by
    rw [← shape_block hr hc]
    exact h.1 _ (block_spec hr hc).2.1
  have vertical (r c) (hc : c < t.width) (hs : r ≤ c ∧ r ≤ t.mate c) :
      x (t.block r c) 3 = !(f c) := by
    induction r with
    | zero => exact h.2 (.base c hc)
    | succ r ih =>
      have hfit := fits r c (by omega) hc
      have hn := (active (show r < t.width by omega) hc).2.1.mpr hs
      have gate : x (t.block r c) (t.cell r c).north = !(x (t.block r c) 3) := by
        cases he : t.cell r c <;> rw [he] at hn hfit <;>
          first | exact hfit | exact hfit.1 | exact absurd hn (by decide)
      rw [h.2 (.up r c hc hs), gate, Bool.not_not]
      exact ih ⟨by omega, by omega⟩
  have horizontal (r : ℕ) (hr : r < t.width) (c : ℕ) (hl : r ≤ c) (hu : c < t.mate r) :
      x (t.block r c) (t.cell r c).east = f r := by
    have hb : t.mate r < t.width := (mate_spec (t := t) hr).1
    induction c, hl using Nat.le_induction with
    | base =>
      have he : t.cell r r = .turnE := by simp [cell, hu]
      have ht := fits r r hr hr
      rw [he] at ht ⊢
      change x _ 4 = !(x _ 3) at ht
      change x _ 4 = _
      rw [ht, vertical r r hr ⟨le_rfl, hu.le⟩, Bool.not_not]
    | succ c hc ih =>
      have ht := fits r (c + 1) hr (by omega)
      obtain ⟨_, _, w, e⟩ := active hr (show c + 1 < t.width by omega)
      have hw := w.mpr ⟨by omega, hu.le⟩
      have he := e.mpr ⟨by omega, hu⟩
      have gate : x (t.block r (c + 1)) (t.cell r (c + 1)).east =
          !(x (t.block r (c + 1)) (t.cell r (c + 1)).west) := by
        cases eq : t.cell r (c + 1) <;> rw [eq] at ht hw he <;>
          first | exact ht | exact ht.2 | exact absurd hw (by decide) | exact absurd he (by decide)
      rw [gate, h.2 (.across r c hr ⟨hc, by omega⟩), Bool.not_not, ih (by omega)]
  have right (r : ℕ) (hr : r < t.width) (hgt : r < t.mate r) : f (t.mate r) = !(f r) := by
    generalize he : t.mate r = d at *
    have hd : d < t.width := he ▸ (mate_spec (t := t) hr).1
    have hd' : t.mate d = r := he ▸ (mate_spec (t := t) hr).2.2
    cases d with
    | zero => omega
    | succ c =>
      have et : t.cell r (c + 1) = .turnW := by simp [cell, he, hgt.ne, hgt]
      have hf := fits r (c + 1) hr hd
      rw [et] at hf
      change x _ 4 = !(x _ 3) at hf
      have hlink := h.2 (.across r c hr ⟨by omega, by omega⟩)
      rw [et, horizontal r hr c (by omega) (by omega)] at hlink
      change x _ 4 = _ at hlink
      rw [hf, vertical r _ hd ⟨hgt.le, hd'.symm.le⟩, Bool.not_not] at hlink
      exact hlink
  refine ⟨f, ?_, ?_⟩
  · intro s hs
    have hb : s < t.layout.size := by change s < t.count + t.width * t.width; omega
    have e := h.1 s hb
    rw [shape_clause hs] at e
    have local_eq (j : ℕ) (hj : j < 6) : f (6 * s + j) = x s (tip j) := by
      simp only [f, show (6 * s + j) / 6 = s by omega, show (6 * s + j) % 6 = j by omega]
    unfold pattern
    simpa only [Shape.Fits, pattern, local_eq 0 (by decide), local_eq 1 (by decide),
      local_eq 2 (by decide),
      local_eq 3 (by decide), local_eq 4 (by decide), local_eq 5 (by decide)] using e
  · intro c hc
    obtain ⟨hl, ne, inv⟩ := mate_spec hc
    rcases lt_or_gt_of_ne ne with hlt | hgt
    · have e := right _ hl (by omega)
      rw [inv] at e
      rw [e, Bool.not_not]
    exact right _ hc hgt

private def ink (a : Cell) (vert horiz : Bool) (i : ℕ) : Bool :=
  if i = a.south then !vert else if i = a.north then vert
  else if i = a.west then !horiz else horiz

private theorem sides (a : Cell) (v w : Bool) :
    (a.south < 12 → ink a v w 3 = !v) ∧ (a.north < 12 → ink a v w a.north = v) ∧
    (a.west < 12 → ink a v w a.west = !w) ∧ (a.east < 12 → ink a v w a.east = w) := by
  cases a <;> simp [ink, Cell.south, Cell.north, Cell.west, Cell.east]

private theorem assign (h : t.routed f) : ∃ x, t.Boundary x := by
  let x (b i : ℕ) := if b < t.count then f (6 * b + offset i)
    else ink (t.cell (t.row b) (t.col b)) (f (t.col b)) (f (t.row b)) i
  have eq (r c : ℕ) (hr : r < t.width) (hc : c < t.width) :
      x (t.block r c) = ink (t.cell r c) (f c) (f r) := by
    obtain ⟨hl, _, e, g⟩ := block_spec hr hc
    funext i
    simp [x, not_lt_of_ge hl, e, g]
  refine ⟨x, ?_, ?_⟩
  · intro b hb
    rcases locate hb with h' | ⟨hr, hc, he⟩
    · rw [shape_clause h']
      have e (j : ℕ) (hj : j < 6) : x b (tip j) = f (6 * b + j) := by
        simp [x, h', (tip_spec hj).2.2]
      simpa only [Shape.Fits, pattern, e 0 (by decide), e 1 (by decide), e 2 (by decide),
        e 3 (by decide), e 4 (by decide), e 5 (by decide)] using h.1 b h'
    generalize t.row b = r at hr he
    generalize t.col b = c at hc he
    subst b
    rw [eq r c hr hc, shape_block hr hc]
    have turnE : (t.cell r c) = .turnE → r = c := by
      unfold cell
      split_ifs <;> intro e <;> first | contradiction | omega
    have turnW : (t.cell r c) = .turnW → c = t.mate r := by
      unfold cell
      split_ifs <;> intro e <;> first | contradiction | omega
    cases e : t.cell r c <;> simp only [Shape.Fits, Cell.shape, ink, Cell.south,
      Nat.succ_ne_self, ↓reduceIte, Cell.north, Nat.reduceEqDiff, Cell.west, Bool.not_not,
      Bool.not_eq_eq_eq_not, and_self]
    · rw [turnE e]
    · rw [turnW e, h.2 r hr, Bool.not_not]
  · intro b i d j he
    cases he with
    | base c hc =>
      have hr : 0 < t.width := by omega
      have hb : c / 6 < t.count := by unfold width at hc; omega
      have hs := (active hr hc).1.mpr ⟨by omega, by omega⟩
      rw [eq 0 c hr hc, (sides _ _ _).1 hs]
      simp [x, hb, (tip_spec (show c % 6 < 6 by omega)).2.2, Nat.div_add_mod]
    | up r c hc h' =>
      have hr : r < t.width := by omega
      have hr' : r + 1 < t.width := by omega
      have hn := (active hr hc).2.1.mpr h'
      have hs := (active hr' hc).1.mpr h'
      rw [eq r c hr hc, eq (r + 1) c hr' hc, (sides _ _ _).1 hs, (sides _ _ _).2.1 hn]
    | across r c hr h' =>
      have hb : t.mate r < t.width := (mate_spec (t := t) hr).1
      have hc : c < t.width := by omega
      have hc' : c + 1 < t.width := by omega
      have he := (active hr hc).2.2.2.mpr h'
      have hw := (active hr hc').2.2.1.mpr ⟨by omega, h'.2⟩
      rw [eq r c hr hc, eq r (c + 1) hr hc', (sides _ _ _).2.2.1 hw, (sides _ _ _).2.2.2 he]

/-- For any nonempty table, the two-color matching problem on its array is feasible
exactly when the table admits a satisfying assignment. -/
theorem feasible (hp : 0 < t.count) :
    PartitionIntoPerfectMatchingsFeasible t.layout.instanceOf ↔ ∃ a, t.accepts a := by
  rw [Layout.feasible (wired hp), ← routed_iff]
  constructor
  · rintro ⟨x, h⟩
    exact recover (exterior h)
  · rintro ⟨f, h⟩
    obtain ⟨x, hx⟩ := assign h
    exact interior hx

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoPerfectMatchingsPlanarCubic.Triples

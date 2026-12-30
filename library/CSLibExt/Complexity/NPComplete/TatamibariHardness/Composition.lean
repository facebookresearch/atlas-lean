/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TatamibariHardness.Templates

/-!
# Joining Tatamibari tiles

The last marked column of a tile is also the first of its neighbor. A physical slot,
in contrast, belongs to just one tile. This distinction allows local cut witnesses to
be assembled without either losing a gap or duplicating a clue.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.Tatamibari

/-- A well-formed horizontal instance laid out in `h` by `w` tiles. At every local
column from 0 through 26 a clue is present exactly at the sum of a prefix of gaps.
The width `w` is positive and counts any margin columns. -/
structure Layout (i : TatamibariInstance) (h w : ℕ) (g : ℕ → ℕ → Shape) : Prop where
  wellFormed : WellFormed i
  horizontal : ∀ j < i.2.2.length, (clueAt i j).2.2 = 1
  height : i.1 = 18 * h
  width : i.2.1 = 26 * w + 1
  positive : 0 < w
  marks : ∀ a < h, ∀ b < w, ∀ y < 18, ∀ x ≤ 26,
    Marked i (18 * a + y) (26 * b + x) ↔
      ∃ as bs, (g a b).gaps y = as ++ bs ∧ as.sum = x

/-- Witnesses for a grid of shapes, matching across each internal seam and with a
margin as the first and last tile of every row. -/
structure Painting (h w : ℕ) (g : ℕ → ℕ → Shape) where
  tile : ℕ → ℕ → Stamp
  shape : ∀ a < h, ∀ b < w, (tile a b).shape = g a b
  horizontal : ∀ a < h, ∀ b, b + 1 < w → (tile a b).right = (tile a (b + 1)).left
  vertical : ∀ a, a + 1 < h → ∀ b < w, (tile a b).bottom = (tile (a + 1) b).top
  margins : ∀ a < h, tile a 0 = .margin ∧ tile a (w - 1) = .margin

variable {i : TatamibariInstance} {h w : ℕ} {g : ℕ → ℕ → Shape}

namespace Layout

/-- Given a layout and a system of cuts, the separated slots hit every prescribed
gap at each in-bounds tile in each local row below 18. -/
theorem hits (l : Layout i h w g) (s : Cuts i) {a b y : ℕ}
    (ha : a < h) (hb : b < w) (hy : y < 18) :
    s.slots.Hits (18 * a + y) (26 * b) ((g a b).gaps y) := by
  obtain ⟨hs, hd⟩ := (g a b).gaps_spec hy
  have := l.height
  have := l.width
  apply s.hits_of_marks (by omega) (by omega) (fun d h => (hd d h).1)
  intro as bs eq
  rw [eq, List.sum_append] at hs
  exact (l.marks a ha b hb y hy _ (by omega)).mpr ⟨as, bs, eq, rfl⟩

private theorem locate {ds : List ℕ} {x : ℕ} (hx : x < ds.sum) :
    ∃ as d bs, ds = as ++ d :: bs ∧ as.sum ≤ x ∧ x < as.sum + d := by
  induction ds generalizing x with
  | nil => simp at hx
  | cons d ds ih =>
    by_cases h : x < d
    · exact ⟨[], d, ds, rfl, by simp, by simpa using h⟩
    rw [List.sum_cons] at hx
    obtain ⟨as, e, bs, eq, hl, hu⟩ := ih (x := x - d) (by omega)
    exact ⟨d :: as, e, bs, by simp [eq], by rw [List.sum_cons]; omega,
      by rw [List.sum_cons]; omega⟩

private theorem avoids {as bs cs ds : List ℕ} {d : ℕ}
    (e : as ++ d :: bs = cs ++ ds) : cs.sum ≤ as.sum ∨ as.sum + d ≤ cs.sum := by
  rcases List.append_eq_append_iff.mp e with ⟨u, rfl, hu⟩ | ⟨u, rfl, _⟩
  · cases u with
    | nil => simp
    | cons a u =>
      simp only [List.cons_append, List.cons.injEq] at hu
      simp only [List.sum_append, List.sum_cons]
      omega
  · simp

private structure Gap (i : TatamibariInstance) (r x a b : ℕ) : Prop where
  lower : a ≤ x
  upper : x < b
  end_lt : b < i.2.1
  small : b ≤ a + 3
  first : Marked i r a
  last : Marked i r b
  clear : ∀ z, Marked i r z → z ≤ a ∨ b ≤ z

private theorem local_gap (l : Layout i h w g) {a b y x d : ℕ} {as bs : List ℕ}
    (ha : a < h) (hb : b < w) (hy : y < 18)
    (e : (g a b).gaps y = as ++ d :: bs) (hl : as.sum ≤ x) (hu : x < as.sum + d) :
    Gap i (18 * a + y) (26 * b + x) (26 * b + as.sum) (26 * b + as.sum + d) := by
  obtain ⟨hs, hd⟩ := (g a b).gaps_spec hy
  rw [e, List.sum_append, List.sum_cons] at hs
  have := (hd d (by simp [e])).2
  have := l.width
  refine ⟨by omega, by omega, by omega, by omega, ?_, ?_, ?_⟩
  · exact (l.marks a ha b hb y hy _ (by omega)).mpr ⟨as, d :: bs, e, rfl⟩
  · rw [Nat.add_assoc]
    exact (l.marks a ha b hb y hy _ (by omega)).mpr
      ⟨as ++ [d], bs, by simp [e], by simp⟩
  · intro z hz
    by_cases h : 26 * b ≤ z ∧ z ≤ 26 * b + 26
    · obtain ⟨cs, ds, eq, he⟩ := (l.marks a ha b hb y hy (z - 26 * b) (by omega)).mp
        (by rwa [Nat.add_sub_of_le h.1])
      have := avoids (e.symm.trans eq)
      omega
    omega

private theorem gap (l : Layout i h w g) {r x : ℕ} (hr : r < i.1) (hx : x + 1 < i.2.1) :
    ∃ a b, Gap i r x a b := by
  have := l.height
  have := l.width
  have hy : r % 18 < 18 := by omega
  have hs := ((g (r / 18) (x / 26)).gaps_spec hy).1
  obtain ⟨as, d, bs, e, hl, hu⟩ := locate (x := x % 26)
    (ds := (g (r / 18) (x / 26)).gaps (r % 18)) (by omega)
  have hg := l.local_gap (by omega) (by omega) hy e hl hu
  rw [Nat.div_add_mod, Nat.div_add_mod] at hg
  exact ⟨_, _, hg⟩

/-- A laid-out board has a horizontal clue in every run of three cells of each row. -/
theorem dense (l : Layout i h w g) : DenseRows i where
  horizontal := l.horizontal
  dense r hr x hx := by
    obtain ⟨a, b, e⟩ := l.gap hr (x := x) (by omega)
    have := e.lower
    have := e.upper
    have := e.small
    by_cases h : x = a
    · obtain ⟨j, hj, rj, xj⟩ := e.first
      exact ⟨j, hj, rj, by omega, by omega⟩
    obtain ⟨j, hj, rj, xj⟩ := e.last
    exact ⟨j, hj, rj, by omega, by omega⟩

end Layout

namespace Painting

private def used (p : Painting h w g) (r x : ℕ) : Prop :=
  ((p.tile (r / 18) (x / 26)).mask (r % 18)).testBit (x % 26)

private theorem local_used (p : Painting h w g) {a b y x : ℕ} (hy : y < 18) (hx : x < 26) :
    p.used (18 * a + y) (26 * b + x) ↔ ((p.tile a b).mask y).testBit x := by
  unfold used
  rw [show (18 * a + y) / 18 = a by omega, show (18 * a + y) % 18 = y by omega,
    show (26 * b + x) / 26 = b by omega, show (26 * b + x) % 26 = x by omega]

private theorem horizontal_spacing (p : Painting h w g) {r x : ℕ} (hr : r < 18 * h)
    (hx : x + 1 < 26 * w) (hu : p.used r x) : ¬p.used r (x + 1) := by
  unfold used at *
  by_cases e : x % 26 = 25
  · rw [e] at hu
    rw [show (x + 1) % 26 = 0 by omega, show (x + 1) / 26 = x / 26 + 1 by omega]
    exact Stamp.horizontal (p.horizontal (r / 18) (by omega) (x / 26) (by omega)) (by omega) hu
  rw [show (x + 1) % 26 = x % 26 + 1 by omega, show (x + 1) / 26 = x / 26 by omega]
  exact Stamp.separated _ (by omega) hu

private theorem vertical_spacing (p : Painting h w g) {r x : ℕ} (hr : r + 1 < 18 * h)
    (hx : x < 26 * w) (hu : p.used r x) : ¬p.used (r + 1) x := by
  unfold used at *
  by_cases e : r % 18 = 17
  · rw [e] at hu
    rw [show (r + 1) % 18 = 0 by omega, show (r + 1) / 18 = r / 18 + 1 by omega]
    exact Stamp.vertical (p.vertical (r / 18) (by omega) (x / 26) (by omega)) hu
  rw [show (r + 1) % 18 = r % 18 + 1 by omega, show (r + 1) / 18 = r / 18 by omega]
  exact Stamp.adjacent _ (by omega) hu

private theorem interior (p : Painting h w g) {r x : ℕ} (hr : r < 18 * h)
    (hx : x < 26 * w) (hu : p.used r x) : 0 < x ∧ x + 1 < 26 * w := by
  obtain ⟨l, r'⟩ := p.margins (r / 18) (by omega)
  obtain ⟨hl, hr'⟩ := Stamp.margin_clear (by omega : r % 18 < 18)
  unfold used at hu
  constructor
  · by_contra! e
    rw [show x / 26 = 0 by omega, l, show x % 26 = 0 by omega, hl] at hu
    contradiction
  · by_contra! e
    rw [show x / 26 = w - 1 by omega, r', show x % 26 = 25 by omega, hr'] at hu
    contradiction

private theorem gap (p : Painting h w g) (l : Layout i h w g) {r x : ℕ}
    (hr : r < i.1) (hx : x + 1 < i.2.1) :
    ∃ a b, Layout.Gap i r x a b ∧ ∃! z, a ≤ z ∧ z < b ∧ p.used r z := by
  have localResult (a b y u : ℕ) (ha : a < h) (hb : b < w) (hy : y < 18) (hu : u < 26) :
      ∃ c d, Layout.Gap i (18 * a + y) (26 * b + u) c d ∧
        ∃! z, c ≤ z ∧ z < d ∧ p.used (18 * a + y) z := by
    have hs := ((g a b).gaps_spec hy).1
    obtain ⟨as, d, bs, e, hl, hv⟩ := Layout.locate (x := u) (ds := (g a b).gaps y) (by omega)
    refine ⟨_, _, l.local_gap ha hb hy e hl hv, ?_⟩
    rw [e, List.sum_append, List.sum_cons] at hs
    rw [← p.shape a ha b hb] at e
    obtain ⟨j, ⟨hj, hit⟩, uniq⟩ := (p.tile a b).one_per_gap hy e
    refine ⟨26 * b + (as.sum + j), ⟨by omega, by omega,
      (p.local_used hy (by omega)).mpr hit⟩, ?_⟩
    rintro z ⟨hz, hz', used⟩
    have eq := uniq (z - (26 * b + as.sum)) ⟨by omega,
      (p.local_used (a := a) (b := b) hy (by omega)).mp
        (by rwa [show 26 * b + (as.sum + (z - (26 * b + as.sum))) = z by omega])⟩
    omega
  have := l.height
  have := l.width
  have e := localResult (r / 18) (x / 26) (r % 18) (x % 26) (by omega) (by omega)
    (by omega) (by omega)
  simpa only [Nat.div_add_mod] using e

private def cut (p : Painting h w g) (r b : ℕ) : Prop :=
  b = 0 ∨ b = 26 * w + 1 ∨ p.used r (b - 1)

private theorem enclose (p : Painting h w g) (l : Layout i h w g)
    {r a b : ℕ} (hr : r < i.1) (hab : a < b) (hw : b ≤ i.2.1)
    (ha : p.cut r a) (hb : p.cut r b) : ∃ z, Marked i r z ∧ a ≤ z ∧ z < b := by
  have := l.width
  have := l.positive
  by_cases h : a = 0
  · obtain ⟨c, d, hg⟩ := l.gap hr (x := 0) (by omega)
    have := hg.lower
    exact ⟨c, hg.first, by omega, by omega⟩
  rcases ha with h | h | ha
  · omega
  · omega
  obtain ⟨c, d, hg, _, _, uniq⟩ := p.gap l hr (x := a - 1) (by omega)
  have := hg.lower
  have := hg.upper
  have := hg.end_lt
  refine ⟨d, hg.last, by omega, ?_⟩
  by_contra! e
  rcases hb with h | h | h
  · omega
  · omega
  have := uniq _ ⟨hg.lower, hg.upper, ha⟩
  have := uniq _ ⟨by omega, by omega, h⟩
  omega

private theorem separate (p : Painting h w g) (l : Layout i h w g)
    {r x y : ℕ} (hr : r < i.1) (hxy : x < y) (hx : Marked i r x) (hy : Marked i r y) :
    ∃ b, p.cut r b ∧ x < b ∧ b ≤ y := by
  have hbound : y < i.2.1 := by
    obtain ⟨j, hj, _, rfl⟩ := hy
    rw [clueAt, List.getD_eq_getElem _ _ hj]
    exact (l.wellFormed.2.2.1 _ (List.getElem_mem hj)).2.1
  obtain ⟨a, b, hg, z, ⟨hl, hu, hit⟩, _⟩ := p.gap l hr (x := x) (by omega)
  have := hg.lower
  have := hg.upper
  have := hg.clear x hx
  have := hg.clear y hy
  exact ⟨z + 1, Or.inr (Or.inr hit), by omega, by omega⟩

private theorem spacing (p : Painting h w g) {r a b : ℕ} (hr : r < 18 * h)
    (hab : a < b) (hw : b ≤ 26 * w + 1) (hp : 0 < w) (ha : p.cut r a) (hb : p.cut r b) :
    a + 2 ≤ b := by
  by_contra! e
  rcases ha with h | h | h
  · rcases hb with g | g | g
    · omega
    · omega
    have := p.interior hr (by omega) g
    omega
  · omega
  have := p.interior hr (by omega) h
  rcases hb with g | g | g <;> [omega; omega; skip]
  apply p.horizontal_spacing hr (by omega) h
  rwa [show a - 1 + 1 = b - 1 by omega]

/-- Matching witnesses across all seams of a laid-out instance with margins on both
sides construct a solution of the original indexed rectangle problem. -/
theorem feasible (p : Painting h w g) (l : Layout i h w g) : TatamibariFeasible i := by
  have := l.height
  have := l.width
  apply (l.dense.feasible_iff_cuts l.wellFormed).mpr
  refine ⟨{
    edge := p.cut
    ends := fun _ _ => ⟨Or.inl rfl, Or.inr (Or.inl l.width)⟩
    spacing := fun _ hr _ _ hab hw => p.spacing (by omega) hab (by omega) l.positive
    separate := fun _ hr _ _ => p.separate l hr
    enclose := fun _ hr _ _ => p.enclose l hr
    staggered := ?_
  }⟩
  intro r hr b hl hu h₁ h₂
  rcases h₁ with h | h | h <;> [omega; omega; skip]
  rcases h₂ with g | g | g <;> [omega; omega; skip]
  exact p.vertical_spacing (by omega) (by omega) h g

end Painting

end MetaMathlibExt.Complexity.NPComplete.Tatamibari

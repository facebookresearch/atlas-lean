/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TatamibariDefs

/-!
# Dense horizontal rows in Tatamibari

A rectangle spanning two rows would contain a clue in each. For the resulting partitions
of individual rows, the four-corner rule has a local description at each internal cut.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.Tatamibari

/-- The clue at index `j`, with the default used by `TatamibariFeasible`. -/
abbrev clueAt (i : TatamibariInstance) (j : ℕ) := i.2.2.getD j (0, 0, 0)

/-- All clues are horizontal and every three consecutive cells in each row contain a clue. -/
structure DenseRows (i : TatamibariInstance) : Prop where
  horizontal : ∀ j < i.2.2.length, (clueAt i j).2.2 = 1
  dense : ∀ r < i.1, ∀ c, c + 3 ≤ i.2.1 →
    ∃ j < i.2.2.length, (clueAt i j).1 = r ∧ c ≤ (clueAt i j).2.1 ∧ (clueAt i j).2.1 < c + 3

/-- A partition of each row into half-open intervals of length at least two, indexed by
the unique clue in each interval. Only indices below the clue count are constrained. -/
structure RowTiling (i : TatamibariInstance) where
  row : ℕ → ℕ
  lo : ℕ → ℕ
  hi : ℕ → ℕ
  bounds : ∀ j < i.2.2.length, row j < i.1 ∧ lo j + 2 ≤ hi j ∧ hi j ≤ i.2.1
  unique : ∀ j < i.2.2.length, ∀ k < i.2.2.length, row j = row k →
    lo j < hi k → lo k < hi j → j = k
  cover : ∀ r < i.1, ∀ c < i.2.1, ∃ j < i.2.2.length, row j = r ∧ lo j ≤ c ∧ c < hi j
  mark : ∀ j < i.2.2.length, ∀ k < i.2.2.length,
    (row j = (clueAt i k).1 ∧ lo j ≤ (clueAt i k).2.1 ∧ (clueAt i k).2.1 < hi j ↔ k = j)

variable {i : TatamibariInstance}

namespace RowTiling

/-- A tile ends at column boundary `b` and another starts there in row `r`. -/
def Joint (t : RowTiling i) (r b : ℕ) : Prop :=
  (∃ j < i.2.2.length, t.row j = r ∧ t.hi j = b) ∧
  (∃ k < i.2.2.length, t.row k = r ∧ t.lo k = b)

/-- No two consecutive rows have a common internal boundary. -/
def Staggered (t : RowTiling i) : Prop := ∀ r b, t.Joint r b → ¬t.Joint (r + 1) b

/-- The four-corner prohibition for the unit-height intervals of a row tiling. -/
def NoFour (t : RowTiling i) : Prop :=
  ¬ ∃ y x : ℕ, ∃ s : Finset ℕ, s.card = 4 ∧ (∀ j ∈ s, j < i.2.2.length) ∧
    ∀ j ∈ s, (y = t.row j ∨ y = t.row j + 1) ∧ (x = t.lo j ∨ x = t.hi j)

/-- For a row tiling, the four-corner prohibition is equivalent to staggered joints.
To rule out four indices at a corner, use `Finset.surjOn_of_injOn_of_card_le` on the four
possible corner orientations. -/
theorem noFour_iff_staggered (t : RowTiling i) : t.NoFour ↔ t.Staggered := by
  constructor
  · rintro h r b ⟨⟨a, ha, ea, fa⟩, c, hc, ec, fc⟩ ⟨⟨d, hd, ed, fd⟩, e, he, ee, fe⟩
    have ac : a ≠ c := by
      rintro rfl
      have := t.bounds a ha
      omega
    have de : d ≠ e := by
      rintro rfl
      have := t.bounds d hd
      omega
    have ne : ∀ u v, t.row u = r → t.row v = r + 1 → u ≠ v := by
      rintro u _ hu hv rfl
      omega
    apply h
    refine ⟨r + 1, b, {a, c, d, e}, Finset.card_eq_four.mpr
      ⟨a, c, d, e, ac, ne a d ea ed, ne a e ea ee, ne c d ec ed, ne c e ec ee, de, rfl⟩,
      ?_, ?_⟩
    · simp [ha, hc, hd, he]
    · simp [ea, fa, ec, fc, ed, fd, ee, fe]
  · rintro h ⟨y, x, s, hs, valid, atPoint⟩
    let f (j : ℕ) := (decide (y = t.row j), decide (x = t.lo j))
    let q : Finset (Bool × Bool) := {(true, true), (true, false), (false, true), (false, false)}
    have maps : Set.MapsTo f s q := by
      intro j _
      change (decide (y = t.row j), decide (x = t.lo j)) ∈ q
      generalize decide (y = t.row j) = a
      generalize decide (x = t.lo j) = b
      cases a <;> cases b <;> decide
    have inj : Set.InjOn f s := by
      intro j hj k hk heq
      have bj := t.bounds j (valid j hj)
      have bk := t.bounds k (valid k hk)
      obtain ⟨yj, xj⟩ := atPoint j hj
      obtain ⟨yk, xk⟩ := atPoint k hk
      simp only [f, Prod.mk.injEq, decide_eq_decide] at heq
      apply t.unique j (valid j hj) k (valid k hk) <;> omega
    have onto := Finset.surjOn_of_injOn_of_card_le f maps inj (by rw [hs]; decide)
    obtain ⟨a, ha, ea⟩ := onto (a := (false, false)) (by decide)
    obtain ⟨b, hb, eb⟩ := onto (a := (false, true)) (by decide)
    obtain ⟨c, hc, ec⟩ := onto (a := (true, false)) (by decide)
    obtain ⟨d, hd, ed⟩ := onto (a := (true, true)) (by decide)
    simp [f] at ea eb ec ed
    have ha' := atPoint a ha
    have hb' := atPoint b hb
    have hc' := atPoint c hc
    exact h (y - 1) x ⟨⟨a, valid a ha, by omega, by omega⟩, b, valid b hb, by omega, by omega⟩
      ⟨⟨c, valid c hc, by omega, by omega⟩, d, valid d hd, by omega, by omega⟩

end RowTiling

/-- For horizontal clues with at least one in every three consecutive cells of any row,
feasibility is equivalent to a row tiling with staggered internal boundaries. -/
theorem DenseRows.feasible_iff (h : DenseRows i) :
    TatamibariFeasible i ↔ ∃ t : RowTiling i, t.Staggered := by
  constructor
  · rintro ⟨f, bounds, disj, cover, marks, shape, corners⟩
    have unit (j : ℕ) (hj : j < i.2.2.length) : (f j).2.2.1 = 1 := by
      obtain ⟨hp, _, hr, hc⟩ := bounds j hj
      have hw := (shape j hj).2.1 (h.horizontal j hj)
      by_contra hne
      have hit (r : ℕ) (ra : (f j).1 ≤ r) (rb : r < (f j).1 + (f j).2.2.1) :
          (clueAt i j).1 = r := by
        obtain ⟨k, hk, eq, hl, hu⟩ := h.dense r (by omega) (f j).2.1 (by omega)
        have e : k = j := (marks j hj k hk).mp
          (show InRect (f j) (clueAt i k).1 (clueAt i k).2.1 from
            ⟨by omega, by omega, hl, by omega⟩)
        exact e ▸ eq
      have h₀ := hit (f j).1 le_rfl (by omega)
      have h₁ := hit ((f j).1 + 1) (by omega) (by omega)
      omega
    let t : RowTiling i := {
      row := fun j => (f j).1
      lo := fun j => (f j).2.1
      hi := fun j => (f j).2.1 + (f j).2.2.2
      bounds := by
        intro j hj
        have := bounds j hj
        have := (shape j hj).2.1 (h.horizontal j hj)
        have := unit j hj
        omega
      unique := by
        intro j hj k hk hr h₁ h₂
        have := bounds j hj
        have := bounds k hk
        by_contra hne
        apply disj j hj k hk hne (f j).1 (max (f j).2.1 (f k).2.1)
        unfold InRect
        omega
      cover := by
        intro r hr c hc
        obtain ⟨j, hj, hjc⟩ := cover r hr c hc
        have := unit j hj
        unfold InRect at hjc
        exact ⟨j, hj, by omega, hjc.2.2⟩
      mark := by
        intro j hj k hk
        have := unit j hj
        rw [← marks j hj k hk]
        unfold InRect clueAt
        omega
    }
    refine ⟨t, t.noFour_iff_staggered.mp ?_⟩
    rintro ⟨y, x, s, hs, hv, he⟩
    refine corners ⟨(y, x), s, hs, hv, ?_⟩
    intro j hj
    simpa only [IsRectCorner, unit j (hv j hj)] using he j hj
  · rintro ⟨t, staggered⟩
    let f (j : ℕ) := (t.row j, t.lo j, 1, t.hi j - t.lo j)
    have edge (j : ℕ) (hj : j < i.2.2.length) :
        t.lo j + (t.hi j - t.lo j) = t.hi j := by
      have := t.bounds j hj
      omega
    refine ⟨f, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j hj
      have := t.bounds j hj
      dsimp [f]
      omega
    · rintro j hj k hk hne r c ⟨hc, hd⟩
      simp only [InRect, f, edge j hj, edge k hk] at hc hd
      exact hne (t.unique j hj k hk (by omega) (by omega) (by omega))
    · intro r hr c hc
      obtain ⟨j, hj, eq, h₁, h₂⟩ := t.cover r hr c hc
      refine ⟨j, hj, ?_⟩
      simp only [InRect, f, edge j hj]
      omega
    · intro j hj k hk
      rw [← t.mark j hj k hk]
      simp only [InRect, f, edge j hj, clueAt]
      omega
    · intro j hj
      have := t.bounds j hj
      have kind := h.horizontal j hj
      simp only [← show clueAt i j = i.2.2.getD j (0, 0, 0) from rfl, kind, f]
      omega
    · rintro ⟨⟨y, x⟩, s, hs, hv, he⟩
      refine t.noFour_iff_staggered.mpr staggered ⟨y, x, s, hs, hv, ?_⟩
      intro j hj
      simpa only [IsRectCorner, f, edge j (hv j hj)] using he j hj

end MetaMathlibExt.Complexity.NPComplete.Tatamibari

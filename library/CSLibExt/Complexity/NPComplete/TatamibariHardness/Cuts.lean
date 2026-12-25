/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TatamibariHardness.Rows

/-!
# Separated cuts

In each row, clues and cuts alternate. A cut at column boundary `b` lies just to the
right of cell `b - 1`. Counting the two outside edges as boundaries makes the same
spacing condition apply at both ends of a row.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.Tatamibari

/-- Cell `(r,x)` carries a clue, of any shape. -/
def Marked (i : TatamibariInstance) (r x : ℕ) : Prop :=
  ∃ j < i.2.2.length, (clueAt i j).1 = r ∧ (clueAt i j).2.1 = x

/-- In each board row the cuts include both boundaries. Distinct cuts within these
boundaries are at least two apart and enclose a marked cell. Distinct marked columns
in the row have a cut between them. Internal cuts avoid those in the next board row. -/
structure Cuts (i : TatamibariInstance) where
  edge : ℕ → ℕ → Prop
  ends : ∀ r < i.1, edge r 0 ∧ edge r i.2.1
  spacing : ∀ r < i.1, ∀ a b, a < b → b ≤ i.2.1 → edge r a → edge r b → a + 2 ≤ b
  separate : ∀ r < i.1, ∀ x y, x < y → Marked i r x → Marked i r y →
    ∃ b, edge r b ∧ x < b ∧ b ≤ y
  enclose : ∀ r < i.1, ∀ a b, a < b → b ≤ i.2.1 → edge r a → edge r b →
    ∃ x, Marked i r x ∧ a ≤ x ∧ x < b
  staggered : ∀ r, r + 1 < i.1 → ∀ b, 0 < b → b < i.2.1 → edge r b → ¬edge (r + 1) b

variable {i : TatamibariInstance}

namespace RowTiling

private def boundary (t : RowTiling i) (r b : ℕ) : Prop :=
  b = 0 ∨ b = i.2.1 ∨ t.Joint r b

private theorem outside (t : RowTiling i) {j b : ℕ} (hj : j < i.2.2.length)
    (hb : t.boundary (t.row j) b) : b ≤ t.lo j ∨ t.hi j ≤ b := by
  have hj' := t.bounds j hj
  rcases hb with rfl | rfl | ⟨⟨k, hk, hr, rfl⟩, _⟩
  · omega
  · omega
  have := t.bounds k hk
  by_cases h : t.lo j < t.hi k ∧ t.lo k < t.hi j
  · have := t.unique j hj k hk hr.symm h.1 h.2
    subst k
    omega
  omega

private theorem right_boundary (t : RowTiling i) {j : ℕ} (hj : j < i.2.2.length) :
    t.boundary (t.row j) (t.hi j) := by
  obtain ⟨hr, hw, hu⟩ := t.bounds j hj
  rcases hu.eq_or_lt with eq | lt
  · exact Or.inr (Or.inl eq)
  obtain ⟨k, hk, rk, hl, hh⟩ := t.cover _ hr _ lt
  refine Or.inr (Or.inr ⟨⟨j, hj, rfl, rfl⟩, k, hk, rk, ?_⟩)
  by_contra h
  have := t.unique k hk j hj rk (by omega) (by omega)
  subst k
  omega

private theorem first_interval (t : RowTiling i) {r a b : ℕ} (hr : r < i.1)
    (hab : a < b) (hw : b ≤ i.2.1) (ha : t.boundary r a) (hb : t.boundary r b) :
    ∃ j < i.2.2.length, t.row j = r ∧ t.lo j = a ∧ t.hi j ≤ b := by
  obtain ⟨j, hj, rfl, hl, hu⟩ := t.cover r hr a (by omega)
  have := t.outside hj ha
  have := t.outside hj hb
  exact ⟨j, hj, rfl, by omega, by omega⟩

/-- A row tiling with staggered joints yields alternating clues and separated cuts. -/
def toCuts (t : RowTiling i) (hs : t.Staggered) : Cuts i where
  edge r b := b = 0 ∨ b = i.2.1 ∨ t.Joint r b
  ends _ _ := ⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩
  spacing _ hr _ _ hab hw ha hb := by
    obtain ⟨j, hj, _, hl, hu⟩ := t.first_interval hr hab hw ha hb
    have := t.bounds j hj
    omega
  separate := by
    rintro r _ x y hxy ⟨j, hj, rfl, rfl⟩ ⟨k, hk, rk, rfl⟩
    obtain ⟨rj, hl, hu⟩ := (t.mark j hj j hj).mpr rfl
    refine ⟨t.hi j, rj ▸ t.right_boundary hj, hu, ?_⟩
    by_contra h
    have e := (t.mark j hj k hk).mp ⟨rj.trans rk.symm, by omega, by omega⟩
    subst k
    omega
  enclose := by
    intro r hr a b hab hw ha hb
    obtain ⟨j, hj, rfl, hl, hu⟩ := t.first_interval hr hab hw ha hb
    have h := (t.mark j hj j hj).mpr rfl
    exact ⟨_, ⟨j, hj, h.1.symm, rfl⟩, by omega, by omega⟩
  staggered := by
    intro r _ b hp hu h₁ h₂
    rcases h₁ with h | h | h <;> [omega; omega; skip]
    rcases h₂ with g | g | g <;> [omega; omega; exact hs r b h g]

end RowTiling

namespace Cuts

/-- In a board row, given marked columns `x < y` within the board with no marked cell
strictly between them, there is exactly one cut after `x` and at or before `y`. -/
theorem gap (s : Cuts i) {r x y : ℕ} (hr : r < i.1) (hxy : x < y) (hy : y < i.2.1)
    (hx : Marked i r x) (hz : Marked i r y)
    (none : ∀ z, x < z → z < y → ¬Marked i r z) :
    ∃! b, s.edge r b ∧ x < b ∧ b ≤ y := by
  obtain ⟨b, hb, hl, hu⟩ := s.separate r hr x y hxy hx hz
  refine ⟨b, ⟨hb, hl, hu⟩, ?_⟩
  rintro c ⟨hc, h₁, h₂⟩
  rcases lt_trichotomy c b with h | h | h
  · obtain ⟨z, hm, ha, hd⟩ := s.enclose r hr c b h (by omega) hc hb
    exact (none z (by omega) (by omega) hm).elim
  · exact h
  · obtain ⟨z, hm, ha, hd⟩ := s.enclose r hr b c h (by omega) hb hc
    exact (none z (by omega) (by omega) hm).elim

private structure Interval (s : Cuts i) (r x a b : ℕ) : Prop where
  lower : a ≤ x
  upper : x < b
  bound : b ≤ i.2.1
  left : s.edge r a
  right : s.edge r b
  clear : ∀ c, s.edge r c → c ≤ a ∨ b ≤ c

private theorem interval (s : Cuts i) {r x : ℕ} (hr : r < i.1) (hx : x < i.2.1) :
    ∃ a b, s.Interval r x a b := by
  classical
  have e : ∃ c, x < c ∧ s.edge r c := ⟨_, hx, (s.ends r hr).2⟩
  refine ⟨Nat.findGreatest (s.edge r) x, Nat.find e, Nat.findGreatest_le x,
    (Nat.find_spec e).1, Nat.find_min' e ⟨hx, (s.ends r hr).2⟩,
    Nat.findGreatest_spec (Nat.zero_le x) (s.ends r hr).1, (Nat.find_spec e).2, ?_⟩
  intro c hc
  rcases le_or_gt c x with h | h
  · exact Or.inl (Nat.le_findGreatest h hc)
  · exact Or.inr (Nat.find_min' e ⟨h, hc⟩)

private theorem Interval.overlap {s : Cuts i} {r x y a b c d : ℕ}
    (p : s.Interval r x a b) (q : s.Interval r y c d) (hl : a < d) (hr : c < b) :
    a = c ∧ b = d := by
  have := p.clear c q.left
  have := p.clear d q.right
  have := q.clear a p.left
  have := q.clear b p.right
  omega

private theorem valid_clue (h : WellFormed i) {j : ℕ} (hj : j < i.2.2.length) :
    (clueAt i j).1 < i.1 ∧ (clueAt i j).2.1 < i.2.1 := by
  rw [clueAt, List.getD_eq_getElem _ _ hj]
  have := h.2.2.1 _ (List.getElem_mem hj)
  exact ⟨this.1, this.2.1⟩

private theorem Interval.only_mark {s : Cuts i} {j k a b : ℕ} (h : WellFormed i)
    (hj : j < i.2.2.length) (hk : k < i.2.2.length)
    (p : s.Interval (clueAt i j).1 (clueAt i j).2.1 a b)
    (hr : (clueAt i j).1 = (clueAt i k).1)
    (hl : a ≤ (clueAt i k).2.1) (hu : (clueAt i k).2.1 < b) : k = j := by
  have h₁ := p.lower
  have h₂ := p.upper
  have hx : Marked i (clueAt i j).1 (clueAt i j).2.1 := ⟨j, hj, rfl, rfl⟩
  have hy : Marked i (clueAt i j).1 (clueAt i k).2.1 := ⟨k, hk, hr.symm, rfl⟩
  have hrow := (valid_clue h hj).1
  have eq : (clueAt i j).2.1 = (clueAt i k).2.1 := by
    rcases lt_trichotomy (clueAt i j).2.1 (clueAt i k).2.1 with lt | eq | gt
    · obtain ⟨c, hc, h₃, h₄⟩ := s.separate _ hrow _ _ lt hx hy
      have := p.clear c hc
      omega
    · exact eq
    · obtain ⟨c, hc, h₃, h₄⟩ := s.separate _ hrow _ _ gt hy hx
      have := p.clear c hc
      omega
  apply (h.2.2.2.getElem_inj_iff (hi := by simpa using hk) (hj := by simpa using hj)).mp
  simp only [List.getElem_map]
  simp only [clueAt, List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hk] at hr eq
  exact Prod.ext hr.symm eq.symm

/-- For a well-formed instance, alternating clues and separated, staggered cuts yield
a staggered partition into rows. The cuts determine the intervals bracketing each clue. -/
theorem exists_rowTiling (s : Cuts i) (h : WellFormed i) : ∃ t : RowTiling i, t.Staggered := by
  have intervals (j : ℕ) : ∃ a b, j < i.2.2.length →
      s.Interval (clueAt i j).1 (clueAt i j).2.1 a b := by
    by_cases hj : j < i.2.2.length
    · obtain ⟨hr, hc⟩ := valid_clue h hj
      obtain ⟨a, b, hab⟩ := s.interval hr hc
      exact ⟨a, b, fun _ => hab⟩
    exact ⟨0, 0, fun hj' => (hj hj').elim⟩
  choose lo hi spec using intervals
  let t : RowTiling i := {
    row := fun j => (clueAt i j).1
    lo := lo
    hi := hi
    bounds := by
      intro j hj
      have p := spec j hj
      have hr := (valid_clue h hj).1
      exact ⟨hr, s.spacing _ hr _ _ (p.lower.trans_lt p.upper) p.bound p.left p.right, p.bound⟩
    unique := by
      intro j hj k hk hr hl hu
      have p := spec j hj
      have q := spec k hk
      rw [← hr] at q
      obtain ⟨e₁, e₂⟩ := p.overlap q hl hu
      exact (p.only_mark h hj hk hr (e₁.symm ▸ q.lower) (e₂.symm ▸ q.upper)).symm
    cover := by
      intro r hr x hx
      obtain ⟨a, b, p⟩ := s.interval hr hx
      obtain ⟨y, ⟨j, hj, rfl, rfl⟩, hl, hu⟩ :=
        s.enclose _ hr a b (p.lower.trans_lt p.upper) p.bound p.left p.right
      have q := spec j hj
      obtain ⟨e₁, e₂⟩ := p.overlap q (hl.trans_lt q.upper) (q.lower.trans_lt hu)
      exact ⟨j, hj, rfl, e₁ ▸ p.lower, e₂ ▸ p.upper⟩
    mark := by
      intro j hj k hk
      have p := spec j hj
      exact ⟨fun e => p.only_mark h hj hk e.1 e.2.1 e.2.2, by
        rintro rfl
        exact ⟨rfl, p.lower, p.upper⟩⟩
  }
  refine ⟨t, ?_⟩
  rintro r b ⟨⟨j, hj, rj, bj⟩, k, hk, rk, bk⟩ ⟨⟨u, hu, ru, bu⟩, _⟩
  have := t.bounds j hj
  have := t.bounds k hk
  have := t.bounds u hu
  apply s.staggered r (by omega) b (by omega) (by omega)
  · rw [← rj, ← bj]
    exact (spec j hj).right
  · rw [← ru, ← bu]
    exact (spec u hu).right

end Cuts

/-- For a well-formed horizontal instance with a clue in each three-cell row window,
a tiling exists exactly when the rows admit alternating, separated, staggered cuts. -/
theorem DenseRows.feasible_iff_cuts (d : DenseRows i) (h : WellFormed i) :
    TatamibariFeasible i ↔ Nonempty (Cuts i) := by
  rw [d.feasible_iff]
  exact ⟨fun ⟨t, hs⟩ => ⟨t.toCuts hs⟩, fun ⟨s⟩ => s.exists_rowTiling h⟩

end MetaMathlibExt.Complexity.NPComplete.Tatamibari

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.SpiralGalaxies.Layout

/-!
# A solved puzzle selects rows of its matrix

A solution of the puzzle `puzzle M (2 * n) m`, with `m ≥ 1`, gives a selection of the rows of the
matrix `M`, exactly one of the rows `2 * k` and `2 * k + 1` for each `k < n`, such that every column
has a true entry in a selected row (`exists_rows_of_feasible`).

Source: derived here.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.SpiralGalaxies.MatrixPuzzle

/-- An owner map of the puzzle of a matrix: a map from cells to centres with the four properties
of `exists_owner`. -/
private structure Owner (M : ℕ → ℕ → Bool) (N m : ℕ) (o : ℕ → ℕ → ℕ × ℕ) : Prop where
  /-- The owner of a cell is a centre: it has a cell of its own on the board. -/
  marked : ∀ r c, r < 8 * N + 2 → c < 14 * m + 3 →
    ∃ u v, u < 8 * N + 2 ∧ v < 14 * m + 3 ∧ Core M N m u v (o r c).1 (o r c).2
  /-- A cell that is not free is owned by its centre. -/
  core : ∀ {r c a b}, r < 8 * N + 2 → c < 14 * m + 3 → Core M N m r c a b → o r c = (a, b)
  /-- Ownership is invariant under the point reflection about the owner. -/
  mirror : ∀ {r c a b}, r < 8 * N + 2 → c < 14 * m + 3 → o r c = (a, b) →
    ∃ r' c', r' < 8 * N + 2 ∧ c' < 14 * m + 3 ∧ r' + r + 1 = a ∧ c' + c + 1 = b ∧
      o r' c' = (a, b)
  /-- A set of cells that meets a galaxy without containing it has a side-adjacent cell of that
  galaxy outside it. -/
  escape : ∀ (S : ℕ → ℕ → Prop) (k : ℕ × ℕ) (r c r' c' : ℕ), r < 8 * N + 2 → c < 14 * m + 3 →
    r' < 8 * N + 2 → c' < 14 * m + 3 → S r c → ¬ S r' c' → o r c = k → o r' c' = k →
      ∃ u v u' v', u < 8 * N + 2 ∧ v < 14 * m + 3 ∧ u' < 8 * N + 2 ∧ v' < 14 * m + 3 ∧
        Beside u v u' v' ∧ S u v ∧ ¬ S u' v' ∧ o u v = k ∧ o u' v' = k

variable {M : ℕ → ℕ → Bool} {N m : ℕ} {o : ℕ → ℕ → ℕ × ℕ}

private theorem exists_owner_puzzle (h : SpiralGalaxiesFeasible (puzzle M N m)) :
    ∃ o, Owner M N m o := by
  obtain ⟨o, h₁, h₂, h₃, h₄⟩ := exists_owner h
  refine ⟨o, fun r c hr hc => ?_, fun {r c a b} hr hc hcore => ?_, fun {r c a b} hr hc hab => ?_,
    h₄⟩
  · obtain ⟨ha, hb, hm⟩ := h₁ r c hr hc
    obtain ⟨ha', hb₀, hb'⟩ := mark_bounds hm hb
    refine ⟨(o r c).1 / 2, ((o r c).2 - 1) / 2, by omega, by omega, core_of_touches hm ?_⟩
    unfold Touches; omega
  · obtain ⟨hm, ht⟩ := hcore.mark
    refine h₂ a b r c ?_ ?_ hm hr hc ht <;> unfold Touches at ht <;> omega
  · exact h₃ r c a b hr hc hab

namespace Owner

/-- **Leaving a region of free cells.** Let `S` be a set of free cells such that every cell beside
one of its cells is in `S` or is not free. Then the owner of a cell `(r, c)` of `S` has a cell of
its own beside a cell of `S` with the same owner, and the reflection of `(r, c)` about its owner
is a free cell with the same owner. -/
private theorem exit (h : Owner M N m o) (S : ℕ → ℕ → Prop) (hS : ∀ u v, S u v → Free N m u v)
    (hcl : ∀ u v u' v', S u v → Beside u v u' v' → ¬ S u' v' → ¬ Free N m u' v')
    {r c : ℕ} (hr : r < 8 * N + 2) (hc : c < 14 * m + 3) (hs : S r c) :
    ∃ a b, o r c = (a, b) ∧
      (∃ u v u' v', S u v ∧ o u v = (a, b) ∧ Beside u v u' v' ∧ Core M N m u' v' a b) ∧
      ∃ r' c', r' < 8 * N + 2 ∧ c' < 14 * m + 3 ∧ r' + r + 1 = a ∧ c' + c + 1 = b ∧
        Free N m r' c' ∧ o r' c' = (a, b) := by
  obtain ⟨⟨a, b⟩, hab⟩ : ∃ k, o r c = k := ⟨_, rfl⟩
  refine ⟨a, b, hab, ?_, ?_⟩
  · obtain ⟨w, x, hw, hx, hwx⟩ := h.marked r c hr hc
    rw [hab] at hwx
    obtain ⟨u, v, u', v', -, -, hu', hv', hbe, hsu, hsu', ho, ho'⟩ :=
      h.escape S (a, b) r c w x hr hc hw hx hs (fun hs' => hwx.1 (hS _ _ hs')) hab
        (h.core hw hx hwx)
    refine ⟨u, v, u', v', hsu, ho, hbe, ?_⟩
    obtain ⟨b', hb'⟩ := exists_core (M := M) (hcl _ _ _ _ hsu hbe hsu')
    have := h.core hu' hv' hb'
    rw [ho'] at this
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj this
    exact hb'
  · obtain ⟨r', c', hr', hc', h₁, h₂, h₃⟩ := h.mirror hr hc hab
    refine ⟨r', c', hr', hc', h₁, h₂, ?_, h₃⟩
    by_contra hf
    obtain ⟨b', hb'⟩ := exists_core (M := M) hf
    have := h.core hr' hc' hb'
    rw [h₃] at this
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj this
    exact (hb'.mirror (by omega) (by omega) : Core M N m r c _ _).1 (hS _ _ hs)

/-- The owner of a free cell without free neighbours: the midpoint of one of the four cells beside
it, with a free cell opposite, or the centre of a pair of cells to its right or to its left. -/
private theorem isolated (h : Owner M N m o) {r c : ℕ} (hr : r < 8 * N + 2) (hc : c < 14 * m + 3)
    (hF : Free N m r c) (hiso : ∀ u v, Beside r c u v → ¬ Free N m u v) :
    (o r c = (2 * r + 1, 2 * c + 3) ∧ Free N m r (c + 2) ∧ c + 2 < 14 * m + 3) ∨
    (o r c = (2 * r + 1, 2 * c - 1) ∧ Free N m r (c - 2) ∧ 2 ≤ c) ∨
    (o r c = (2 * r + 3, 2 * c + 1) ∧ Free N m (r + 2) c ∧ r + 2 < 8 * N + 2) ∨
    (o r c = (2 * r - 1, 2 * c + 1) ∧ Free N m (r - 2) c ∧ 2 ≤ r) ∨
    (o r c = (2 * r + 1, 2 * c + 4) ∧ Dom M N m r (c + 1)) ∨
    (o r c = (2 * r + 1, 2 * c - 2) ∧ Dom M N m r (c - 2) ∧ 2 ≤ c) := by
  obtain ⟨a, b, hab, ⟨u, v, u', v', ⟨rfl, rfl⟩, -, hbe, hcore⟩, r', c', hr', hc', h₁, h₂, hF', -⟩ :=
    h.exit (fun u v => u = r ∧ v = c) (by rintro _ _ ⟨rfl, rfl⟩; exact hF)
      (by rintro _ _ _ _ ⟨rfl, rfl⟩ hb _; exact hiso _ _ hb) hr hc ⟨rfl, rfl⟩
  rw [hab]
  obtain ⟨hnf, rfl, hcore⟩ := hcore
  have hdom (x y : ℕ) (hd : Dom M N m x y) : x % 8 = 1 ∧ (y % 14 = 2 ∨ y % 14 = 7) :=
    ⟨hd.2.1, hd.2.2.2.1⟩
  rcases hbe with ⟨rfl, hv | hv⟩ | ⟨rfl, hu | hu⟩
  · -- the owner is on the right
    subst hv
    obtain rfl : r' = u := by omega
    rcases hcore with ⟨rfl, hd⟩ | ⟨rfl, -, hd⟩ | ⟨rfl, -⟩
    · exact .inr (.inr (.inr (.inr (.inl ⟨rfl, hd⟩))))
    · exact (hd.not_free (by simpa using hF)).elim
    · obtain rfl : c' = v + 2 := by omega
      exact .inl ⟨rfl, hF', hc'⟩
  · -- the owner is on the left
    subst hv
    obtain rfl : r' = u := by omega
    rcases hcore with ⟨rfl, hd⟩ | ⟨rfl, hv, hd⟩ | ⟨rfl, -⟩
    · exact (hd.not_free_succ hF).elim
    · refine .inr (.inr (.inr (.inr (.inr ⟨by congr 1, ?_, by omega⟩))))
      rwa [show v' + 1 - 2 = v' - 1 by omega]
    · obtain rfl : c' = v' + 1 - 2 := by omega
      exact .inr (.inl ⟨by congr 1, hF', by omega⟩)
  · -- the owner is below
    subst hu
    rcases hcore with ⟨rfl, hd⟩ | ⟨rfl, hv, hd⟩ | ⟨rfl, -⟩
    · have := hdom _ _ hd
      unfold Free at hF hF'; omega
    · have := hdom _ _ hd
      unfold Free at hF hF'; omega
    · obtain rfl : c' = v := by omega
      obtain rfl : r' = u + 2 := by omega
      exact .inr (.inr (.inl ⟨by congr 1, hF', hr'⟩))
  · -- the owner is above
    subst hu
    rcases hcore with ⟨rfl, hd⟩ | ⟨rfl, hv, hd⟩ | ⟨rfl, -⟩
    · have := hdom _ _ hd
      unfold Free at hF hF'; omega
    · have := hdom _ _ hd
      unfold Free at hF hF'; omega
    · obtain rfl : c' = v := by omega
      obtain rfl : r' = u' + 1 - 2 := by omega
      exact .inr (.inr (.inr (.inl ⟨by congr 1, hF', by omega⟩)))

/-- The reflection of a cell about its owner has the same owner. -/
private theorem reflect (h : Owner M N m o) {r c r' c' a b : ℕ} (hr : r < 8 * N + 2)
    (hc : c < 14 * m + 3) (hr' : r' < 8 * N + 2) (hc' : c' < 14 * m + 3)
    (ha : r' + r + 1 = a) (hb : c' + c + 1 = b) : o r c = (a, b) ↔ o r' c' = (a, b) := by
  constructor <;> intro ho
  · obtain ⟨r'', c'', -, -, h₁, h₂, h₃⟩ := h.mirror hr hc ho
    obtain rfl : r'' = r' := by omega
    obtain rfl : c'' = c' := by omega
    exact h₃
  · obtain ⟨r'', c'', -, -, h₁, h₂, h₃⟩ := h.mirror hr' hc' ho
    obtain rfl : r'' = r := by omega
    obtain rfl : c'' = c := by omega
    exact h₃

/-- **A signal passes a cell.** If a cell has one of two owners, then the cell opposite to it about
the first owner has that owner exactly when the cell opposite to it about the second owner does
not have the second. -/
private theorem pass (h : Owner M N m o) {r c a b a' b' : ℕ} (u v u' v' : ℕ) (hr : r < 8 * N + 2)
    (hc : c < 14 * m + 3) (hor : o r c = (a, b) ∨ o r c = (a', b')) (hu : u < 8 * N + 2)
    (hv : v < 14 * m + 3) (hu' : u' < 8 * N + 2) (hv' : v' < 14 * m + 3) (ha : u + r + 1 = a)
    (hb : v + c + 1 = b) (ha' : u' + r + 1 = a') (hb' : v' + c + 1 = b')
    (hne : ¬ (a = a' ∧ b = b')) : o u v = (a, b) ↔ ¬ o u' v' = (a', b') := by
  rw [← h.reflect hr hc hu hv ha hb, ← h.reflect hr hc hu' hv' ha' hb']
  constructor
  · intro h₁ h₂
    rw [h₁] at h₂
    exact hne (Prod.mk.inj h₂)
  · intro h₁
    exact hor.resolve_right h₁

/- Determine the two possible owners of a free cell without free neighbours. -/
local macro "two_owners " h:ident r:term:max c:term:max : tactic => `(tactic| (
  rcases ($h).isolated (r := $r) (c := $c) (by omega) (by omega) (by unfold Free; omega)
    (by intro u v hb; unfold Beside at hb; unfold Free; omega) with
    ⟨e, f, _⟩ | ⟨e, f, _⟩ | ⟨e, f, _⟩ | ⟨e, f, _⟩ | ⟨-, f⟩ | ⟨-, f, -⟩ <;> first
  | exact .inl (e.trans (Prod.ext (by dsimp only; omega) (by first | rfl | (dsimp only; omega))))
  | exact .inr (e.trans (Prod.ext (by dsimp only; omega) (by first | rfl | (dsimp only; omega))))
  | exact absurd f (by unfold Free; omega)
  | exact absurd f.2.1 (by omega)))

private theorem wire_a (h : Owner M N m o) {i j : ℕ} (hi : i < N) (hj : j < m) :
    o (8 * i) (14 * j + 6) = (16 * i + 1, 28 * j + 15) ↔
      ¬ o (8 * i) (14 * j + 10) = (16 * i + 1, 28 * j + 19) := by
  refine h.pass (r := 8 * i) (c := 14 * j + 8) _ _ _ _ (by omega) (by omega) ?_ (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  two_owners h (8 * i) (14 * j + 8)

private theorem wire_b (h : Owner M N m o) {i j : ℕ} (hi : i < N) (hj : j < m) :
    o (8 * i) (14 * j + 8) = (16 * i + 1, 28 * j + 19) ↔
      ¬ o (8 * i + 2) (14 * j + 10) = (16 * i + 3, 28 * j + 21) := by
  refine h.pass (r := 8 * i) (c := 14 * j + 10) _ _ _ _ (by omega) (by omega) ?_ (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  two_owners h (8 * i) (14 * j + 10)

private theorem wire_c (h : Owner M N m o) {i j : ℕ} (hi : i < N) (hj : j < m) :
    o (8 * i) (14 * j + 10) = (16 * i + 3, 28 * j + 21) ↔
      ¬ o (8 * i + 2) (14 * j + 12) = (16 * i + 5, 28 * j + 23) := by
  refine h.pass (r := 8 * i + 2) (c := 14 * j + 10) _ _ _ _ (by omega) (by omega) ?_ (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  two_owners h (8 * i + 2) (14 * j + 10)

private theorem wire_d (h : Owner M N m o) {i j : ℕ} (hi : i < N) (hj : j < m) :
    o (8 * i + 2) (14 * j + 10) = (16 * i + 5, 28 * j + 23) ↔
      ¬ o (8 * i + 2) (14 * j + 14) = (16 * i + 5, 28 * j + 27) := by
  refine h.pass (r := 8 * i + 2) (c := 14 * j + 12) _ _ _ _ (by omega) (by omega) ?_ (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  two_owners h (8 * i + 2) (14 * j + 12)

private theorem wire_e (h : Owner M N m o) {i j : ℕ} (hi : i < N) (hj : j < m) :
    o (8 * i + 2) (14 * j + 12) = (16 * i + 5, 28 * j + 27) ↔
      ¬ o (8 * i + 2) (14 * j + 16) = (16 * i + 5, 28 * j + 31) := by
  refine h.pass (r := 8 * i + 2) (c := 14 * j + 14) _ _ _ _ (by omega) (by omega) ?_ (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  two_owners h (8 * i + 2) (14 * j + 14)

private theorem wire_f (h : Owner M N m o) {i j : ℕ} (hi : i < N) (hj : j < m) :
    o (8 * i + 2) (14 * j) = (16 * i + 5, 28 * j + 3) ↔
      ¬ o (8 * i + 2) (14 * j + 4) = (16 * i + 5, 28 * j + 7) := by
  refine h.pass (r := 8 * i + 2) (c := 14 * j + 2) _ _ _ _ (by omega) (by omega) ?_ (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  two_owners h (8 * i + 2) (14 * j + 2)

/-- **The signal of a row crosses a tile.** The owner of the cell `(2, 4)` of a tile is the
midpoint of the cell `(2, 3)` exactly when this holds in the next tile. The hypothesis `hg` says
that the pair of galaxies in the middle of the tile passes the signal. -/
private theorem wire_tile (h : Owner M N m o) {i j : ℕ} (hi : i < N) (hj : j + 1 < m)
    (hg : o (8 * i + 2) (14 * j + 4) = (16 * i + 5, 28 * j + 7) ↔
      o (8 * i) (14 * j + 6) = (16 * i + 1, 28 * j + 15)) :
    o (8 * i + 2) (14 * j + 4) = (16 * i + 5, 28 * j + 7) ↔
      o (8 * i + 2) (14 * (j + 1) + 4) = (16 * i + 5, 28 * (j + 1) + 7) := by
  have hj' : j < m := by omega
  -- the two ends of a link have the same owner
  have hb : o (8 * i) (14 * j + 8) = (16 * i + 1, 28 * j + 19) ↔
      o (8 * i) (14 * j + 10) = (16 * i + 1, 28 * j + 19) := by
    apply h.reflect <;> omega
  have hc : o (8 * i) (14 * j + 10) = (16 * i + 3, 28 * j + 21) ↔
      o (8 * i + 2) (14 * j + 10) = (16 * i + 3, 28 * j + 21) := by
    apply h.reflect <;> omega
  have hd : o (8 * i + 2) (14 * j + 10) = (16 * i + 5, 28 * j + 23) ↔
      o (8 * i + 2) (14 * j + 12) = (16 * i + 5, 28 * j + 23) := by
    apply h.reflect <;> omega
  have he : o (8 * i + 2) (14 * j + 12) = (16 * i + 5, 28 * j + 27) ↔
      o (8 * i + 2) (14 * j + 14) = (16 * i + 5, 28 * j + 27) := by
    apply h.reflect <;> omega
  have hf : o (8 * i + 2) (14 * j + 14) = (16 * i + 5, 28 * j + 31) ↔
      o (8 * i + 2) (14 * j + 16) = (16 * i + 5, 28 * j + 31) := by
    apply h.reflect <;> omega
  have hg' : o (8 * i + 2) (14 * j + 14) = (16 * i + 5, 28 * j + 31) ↔
      ¬ o (8 * i + 2) (14 * j + 18) = (16 * i + 5, 28 * j + 35) := h.wire_f hi hj
  rw [show 14 * (j + 1) + 4 = 14 * j + 18 by omega,
    show 28 * (j + 1) + 7 = 28 * j + 35 by omega, hg, h.wire_a hi hj', ← hb, h.wire_b hi hj',
    ← hc, h.wire_c hi hj', ← hd, h.wire_d hi hj', ← he, h.wire_e hi hj', ← hf, hg']
  simp only [not_not]

/-- The lower cell of the left pair of a tile is owned by the cell on its left or, with the upper
cell, by the cell in the middle of the tile. -/
private theorem gadget_left (h : Owner M N m o) {i j : ℕ} (hi : i < N) (hj : j < m) :
    o (8 * i + 2) (14 * j + 4) = (16 * i + 5, 28 * j + 7) ∨
      (o (8 * i + 2) (14 * j + 4) = (16 * i + 3, 28 * j + 11) ∧
        o (8 * i + 1) (14 * j + 4) = (16 * i + 3, 28 * j + 11)) := by
  obtain ⟨a, b, hab, ⟨u, v, u', v', huv, ho, hbe, hnf, ha, hcore⟩, r', c', -, -, h₁, h₂, hF', -⟩ :=
    h.exit (fun u v => (u = 8 * i + 1 ∨ u = 8 * i + 2) ∧ v = 14 * j + 4)
      (by rintro u v ⟨hu, rfl⟩; unfold Free; omega)
      (by rintro u v u' v' ⟨hu, rfl⟩ hbe hS; unfold Beside at hbe; unfold Free; omega)
      (r := 8 * i + 2) (c := 14 * j + 4) (by omega) (by omega) ⟨by omega, rfl⟩
  have hdom (x y : ℕ) (hd : Dom M N m x y) : x % 8 = 1 ∧ (y % 14 = 2 ∨ y % 14 = 7) :=
    ⟨hd.2.1, hd.2.2.2.1⟩
  obtain ⟨hu, rfl⟩ := huv
  rcases hu with rfl | rfl
  · -- the galaxy enters the pair through its upper cell
    rcases hbe with ⟨rfl, rfl | hv⟩ | ⟨rfl, rfl | hu⟩
    · rcases hcore with ⟨rfl, hd⟩ | ⟨rfl, -, hd⟩ | ⟨rfl, -⟩
      · have := hdom _ _ hd; omega
      · have := hdom _ _ hd; omega
      · refine .inr ⟨hab.trans ?_, ho.trans ?_⟩ <;>
          exact Prod.ext (by dsimp only; omega) (by dsimp only; omega)
    · obtain rfl : v' = 14 * j + 3 := by omega
      exfalso
      rcases hcore with ⟨rfl, hd⟩ | ⟨rfl, -, hd⟩ | ⟨rfl, -⟩ <;> unfold Free at hF' <;> omega
    · exact absurd (by unfold Free; omega) hnf
    · exfalso
      rcases hcore with ⟨rfl, hd⟩ | ⟨rfl, -, hd⟩ | ⟨rfl, -⟩ <;> unfold Free at hF' <;> omega
  · -- the galaxy enters the pair through its lower cell
    have hb : b = 2 * v' + 1 := by
      rcases hcore with ⟨-, hd⟩ | ⟨-, -, hd⟩ | ⟨hb, -⟩
      · have := hdom _ _ hd; unfold Beside at hbe; unfold Free at hnf; omega
      · have := hdom _ _ hd; unfold Beside at hbe; unfold Free at hnf; omega
      · exact hb
    rcases hbe with ⟨rfl, rfl | hv⟩ | ⟨rfl, rfl | hu⟩
    · exfalso; unfold Free at hF'; omega
    · exact .inl (hab.trans (Prod.ext (by dsimp only; omega) (by dsimp only; omega)))
    · exfalso; unfold Free at hF'; omega
    · exact absurd (by unfold Free; omega) hnf

/-- The upper cell of the right pair of a tile is owned by the cell on its right or by the cell in
the middle of the tile. -/
private theorem gadget_right (h : Owner M N m o) {i j : ℕ} (hi : i < N) (hj : j < m) :
    o (8 * i) (14 * j + 6) = (16 * i + 1, 28 * j + 15) ∨
      o (8 * i) (14 * j + 6) = (16 * i + 3, 28 * j + 11) := by
  obtain ⟨a, b, hab, ⟨u, v, u', v', huv, ho, hbe, hnf, ha, hcore⟩, r', c', -, -, h₁, h₂, hF', -⟩ :=
    h.exit (fun u v => (u = 8 * i ∨ u = 8 * i + 1) ∧ v = 14 * j + 6)
      (by rintro u v ⟨hu, rfl⟩; unfold Free; omega)
      (by rintro u v u' v' ⟨hu, rfl⟩ hbe hS; unfold Beside at hbe; unfold Free; omega)
      (r := 8 * i) (c := 14 * j + 6) (by omega) (by omega) ⟨by omega, rfl⟩
  have hdom (x y : ℕ) (hd : Dom M N m x y) : x % 8 = 1 ∧ (y % 14 = 2 ∨ y % 14 = 7) :=
    ⟨hd.2.1, hd.2.2.2.1⟩
  rw [hab]
  obtain ⟨hu, rfl⟩ := huv
  rcases hu with rfl | rfl
  · -- the galaxy enters the pair through its upper cell
    have hb : b = 2 * v' + 1 := by
      rcases hcore with ⟨-, hd⟩ | ⟨-, -, hd⟩ | ⟨hb, -⟩
      · have := hdom _ _ hd; unfold Beside at hbe; unfold Free at hnf; omega
      · have := hdom _ _ hd; unfold Beside at hbe; unfold Free at hnf; omega
      · exact hb
    rcases hbe with ⟨rfl, rfl | hv⟩ | ⟨rfl, rfl | hu⟩
    · exact .inl (Prod.ext (by dsimp only; omega) (by dsimp only; omega))
    · exfalso; unfold Free at hF'; omega
    · exact absurd (by unfold Free; omega) hnf
    · exfalso; unfold Free at hF'; omega
  · -- the galaxy enters the pair through its lower cell
    rcases hbe with ⟨rfl, rfl | hv⟩ | ⟨rfl, rfl | hu⟩
    · exfalso
      rcases hcore with ⟨rfl, hd⟩ | ⟨rfl, -, hd⟩ | ⟨rfl, -⟩ <;> unfold Free at hF' <;> omega
    · rcases hcore with ⟨rfl, hd⟩ | ⟨rfl, -, hd⟩ | ⟨rfl, -⟩
      · have := hdom _ _ hd; omega
      · have := hdom _ _ hd; omega
      · exact .inr (Prod.ext (by dsimp only; omega) (by dsimp only; omega))
    · exfalso
      rcases hcore with ⟨rfl, hd⟩ | ⟨rfl, -, hd⟩ | ⟨rfl, -⟩ <;> unfold Free at hF' <;> omega
    · exact absurd (by unfold Free; omega) hnf

/-- The middle of a tile passes the signal of its row. -/
private theorem gadget_pass (h : Owner M N m o) {i j : ℕ} (hi : i < N) (hj : j < m) :
    o (8 * i + 2) (14 * j + 4) = (16 * i + 5, 28 * j + 7) ↔
      o (8 * i) (14 * j + 6) = (16 * i + 1, 28 * j + 15) := by
  have hr : o (8 * i + 2) (14 * j + 4) = (16 * i + 3, 28 * j + 11) ↔
      o (8 * i) (14 * j + 6) = (16 * i + 3, 28 * j + 11) := by
    apply h.reflect <;> omega
  constructor
  · intro h₁
    refine (h.gadget_right hi hj).resolve_right fun h₂ => ?_
    rw [← hr, h₁] at h₂
    have := (Prod.mk.inj h₂).1
    omega
  · intro h₁
    refine (h.gadget_left hi hj).resolve_right fun h₂ => ?_
    rw [hr, h₁] at h₂
    have := (Prod.mk.inj h₂.1).1
    omega

/-- **The signal of a row is constant.** -/
private theorem signal_const (h : Owner M N m o) {i : ℕ} (hi : i < N) {j : ℕ} (hj : j < m) :
    o (8 * i + 2) (14 * j + 4) = (16 * i + 5, 28 * j + 7) ↔
      o (8 * i + 2) 4 = (16 * i + 5, 7) := by
  induction j with
  | zero => simp
  | succ j ih => rw [← ih (by omega), h.wire_tile hi hj (h.gadget_pass hi (by omega))]

/-- **Two joined rows carry opposite signals.** -/
private theorem signal_turn (h : Owner M N m o) (hm : 0 < m) {k : ℕ} (hk : 2 * k + 1 < N) :
    o (8 * (2 * k + 1) + 2) 4 = (16 * (2 * k + 1) + 5, 7) ↔
      ¬ o (8 * (2 * k) + 2) 4 = (16 * (2 * k) + 5, 7) := by
  have e₁ := h.wire_f (i := 2 * k) (j := 0) (by omega) hm
  have e₂ := h.wire_f (i := 2 * k + 1) (j := 0) (by omega) hm
  simp only [Nat.mul_zero, Nat.zero_add] at e₁ e₂
  -- the free cells of the first column between the two rows
  have h₁ : o (8 * (2 * k) + 2) 2 = (16 * (2 * k) + 5, 3) ↔
      ¬ o (16 * k + 4) 0 = (32 * k + 7, 1) := by
    refine h.pass (r := 16 * k + 2) (c := 0) _ _ _ _ (by omega) (by omega) ?_ (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    two_owners h (16 * k + 2) 0
  have h₂ : o (8 * (2 * k) + 2) 0 = (32 * k + 7, 1) ↔ ¬ o (16 * k + 6) 0 = (32 * k + 11, 1) := by
    refine h.pass (r := 16 * k + 4) (c := 0) _ _ _ _ (by omega) (by omega) ?_ (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    two_owners h (16 * k + 4) 0
  have h₃ : o (16 * k + 4) 0 = (32 * k + 11, 1) ↔ ¬ o (16 * k + 8) 0 = (32 * k + 15, 1) := by
    refine h.pass (r := 16 * k + 6) (c := 0) _ _ _ _ (by omega) (by omega) ?_ (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    two_owners h (16 * k + 6) 0
  have h₄ : o (16 * k + 6) 0 = (32 * k + 15, 1) ↔
      ¬ o (8 * (2 * k + 1) + 2) 0 = (32 * k + 19, 1) := by
    refine h.pass (r := 16 * k + 8) (c := 0) _ _ _ _ (by omega) (by omega) ?_ (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    two_owners h (16 * k + 8) 0
  have h₅ : o (16 * k + 8) 0 = (32 * k + 19, 1) ↔
      ¬ o (8 * (2 * k + 1) + 2) 2 = (16 * (2 * k + 1) + 5, 3) := by
    refine h.pass (r := 16 * k + 10) (c := 0) _ _ _ _ (by omega) (by omega) ?_ (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    two_owners h (16 * k + 10) 0
  -- the two ends of a link have the same owner
  have g₁ : o (8 * (2 * k) + 2) 0 = (16 * (2 * k) + 5, 3) ↔
      o (8 * (2 * k) + 2) 2 = (16 * (2 * k) + 5, 3) := by apply h.reflect <;> omega
  have g₂ : o (8 * (2 * k) + 2) 0 = (32 * k + 7, 1) ↔ o (16 * k + 4) 0 = (32 * k + 7, 1) := by
    apply h.reflect <;> omega
  have g₃ : o (16 * k + 4) 0 = (32 * k + 11, 1) ↔ o (16 * k + 6) 0 = (32 * k + 11, 1) := by
    apply h.reflect <;> omega
  have g₄ : o (16 * k + 6) 0 = (32 * k + 15, 1) ↔ o (16 * k + 8) 0 = (32 * k + 15, 1) := by
    apply h.reflect <;> omega
  have g₅ : o (16 * k + 8) 0 = (32 * k + 19, 1) ↔
      o (8 * (2 * k + 1) + 2) 0 = (32 * k + 19, 1) := by apply h.reflect <;> omega
  have g₆ : o (8 * (2 * k + 1) + 2) 0 = (16 * (2 * k + 1) + 5, 3) ↔
      o (8 * (2 * k + 1) + 2) 2 = (16 * (2 * k + 1) + 5, 3) := by apply h.reflect <;> omega
  rw [← not_iff_comm.1 (iff_comm.1 e₂), g₆, ← not_iff_comm.1 (iff_comm.1 h₅), g₅,
    ← not_iff_comm.1 (iff_comm.1 h₄), g₄, ← not_iff_comm.1 (iff_comm.1 h₃), g₃,
    ← not_iff_comm.1 (iff_comm.1 h₂), g₂, ← not_iff_comm.1 (iff_comm.1 h₁), ← g₁, e₁]
  simp only [not_not]

/-- **Every column has a rung.** In each column of tiles some tile with a true entry owns, through
the centre at the midpoint of a side, the free cell of the left line in its second row. -/
private theorem exists_rung (h : Owner M N m o) {j : ℕ} (hj : j < m) :
    ∃ i < N, M i j = true ∧ o (8 * i + 1) (14 * j + 1) = (16 * i + 3, 28 * j + 6) := by
  by_contra hno
  have key : ∀ k ≤ 4 * N, (k % 2 = 0 → o (2 * k + 1) (14 * j + 1) = (4 * k + 5, 28 * j + 3)) ∧
      (k % 2 = 1 → o (2 * k + 1) (14 * j + 1) = (4 * k + 1, 28 * j + 3)) := by
    have hor (k : ℕ) (hk : k ≤ 4 * N) :
        (o (2 * k + 1) (14 * j + 1) = (4 * k + 5, 28 * j + 3) ∧ k < 4 * N) ∨
          (o (2 * k + 1) (14 * j + 1) = (4 * k + 1, 28 * j + 3) ∧ 1 ≤ k) := by
      rcases h.isolated (r := 2 * k + 1) (c := 14 * j + 1) (by omega) (by omega)
        (by unfold Free; omega) (by intro u v hb; unfold Beside at hb; unfold Free; omega) with
        ⟨e, f, _⟩ | ⟨e, f, _⟩ | ⟨e, f, _⟩ | ⟨e, f, _⟩ | ⟨e, f⟩ | ⟨-, f, _⟩
      · exact absurd f (by unfold Free; omega)
      · exact absurd f (by unfold Free; omega)
      · exact .inl ⟨e.trans (Prod.ext (by dsimp only; omega) (by dsimp only; omega)), by omega⟩
      · exact .inr ⟨e.trans (Prod.ext (by dsimp only; omega) (by dsimp only; omega)), by omega⟩
      · obtain ⟨f₁, f₂, -, -, f₅⟩ := f
        obtain ⟨i, rfl⟩ : ∃ i, k = 4 * i := ⟨k / 4, by omega⟩
        refine absurd ⟨i, by omega, ?_, ?_⟩ hno
        · rwa [show (2 * (4 * i) + 1) / 8 = i by omega, show (14 * j + 1 + 1) / 14 = j by omega]
            at f₅
        · rw [show 8 * i + 1 = 2 * (4 * i) + 1 by omega]
          exact e.trans (Prod.ext (by dsimp only; omega) (by dsimp only; omega))
      · have := f.2.2.2.1; omega
    intro k hk
    induction k with
    | zero =>
      refine ⟨fun _ => ?_, by omega⟩
      rcases hor 0 hk with ⟨e, -⟩ | ⟨-, e⟩
      · exact e
      · omega
    | succ k ih =>
      obtain ⟨ih₀, ih₁⟩ := ih (by omega)
      have hrefl : o (2 * k + 1) (14 * j + 1) = (4 * k + 5, 28 * j + 3) ↔
          o (2 * (k + 1) + 1) (14 * j + 1) = (4 * k + 5, 28 * j + 3) := by
        apply h.reflect <;> omega
      constructor
      · intro hk'
        rcases hor (k + 1) hk with ⟨e, -⟩ | ⟨e, -⟩
        · exact e
        · rw [show 4 * (k + 1) + 1 = 4 * k + 5 by omega, ← hrefl, ih₁ (by omega)] at e
          have := (Prod.mk.inj e).1
          omega
      · intro hk'
        rw [show 4 * (k + 1) + 1 = 4 * k + 5 by omega, ← hrefl]
        exact ih₀ (by omega)
  -- the last cell of the line has no partner
  obtain ⟨r', c', hr', -, h₁, -⟩ :=
    h.mirror (by omega) (by omega) ((key (4 * N) le_rfl).1 (by omega))
  omega

/-- A tile whose left line enters the rung carries the signal. -/
private theorem signal_of_rung (h : Owner M N m o) {i j : ℕ} (hi : i < N) (hj : j < m)
    (hr : o (8 * i + 1) (14 * j + 1) = (16 * i + 3, 28 * j + 6)) :
    o (8 * i + 2) (14 * j + 4) = (16 * i + 5, 28 * j + 7) := by
  refine (h.gadget_left hi hj).resolve_right fun h₂ => ?_
  have : o (8 * i + 1) (14 * j + 4) = (16 * i + 3, 28 * j + 6) :=
    (h.reflect (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).1 hr
  rw [h₂.2] at this
  have := (Prod.mk.inj this).2
  omega

end Owner

/- **A solved puzzle selects rows.** From a solution of the puzzle of a matrix with `2 * n` rows
and `m ≥ 1` columns one gets a selection of rows, exactly one of the rows `2 * k` and `2 * k + 1`
for each `k < n`, such that every column has a true entry in a selected row. -/
theorem exists_rows_of_feasible {n : ℕ} (hm : 0 < m)
    (h : SpiralGalaxiesFeasible (puzzle M (2 * n) m)) :
    ∃ t : ℕ → Bool, (∀ k < n, t (2 * k + 1) = !t (2 * k)) ∧
      ∀ j < m, ∃ i < 2 * n, M i j = true ∧ t i = true := by
  obtain ⟨o, h⟩ := exists_owner_puzzle h
  refine ⟨fun i => decide (o (8 * i + 2) 4 = (16 * i + 5, 7)), fun k hk => ?_, fun j hj => ?_⟩
  · simp only [h.signal_turn hm (k := k) (by omega), decide_not]
  · obtain ⟨i, hi, hM, hr⟩ := h.exists_rung hj
    exact ⟨i, hi, hM, decide_eq_true ((h.signal_const hi hj).1 (h.signal_of_rung hi hj hr))⟩

end MetaMathlibExt.Complexity.NPComplete.SpiralGalaxies.MatrixPuzzle

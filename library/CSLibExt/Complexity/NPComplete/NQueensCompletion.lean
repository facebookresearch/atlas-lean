/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.NQueensCompletionMemNP
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Karp.ColorComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# SAT reduces to N-QUEENS COMPLETION

The theorem `satDec_polyManyOneRed_nQueensCompletion` gives a polynomial-time reduction
from SAT to N-QUEENS COMPLETION on all bit strings. It first reduces SAT to graph
three-coloring. Each vertex has three possible cycles in a matching of the unoccupied
rows and columns. Two adjacent vertices that choose the same color force a pair of
queens onto the same diagonal. The proof bounds the board size by a polynomial in
the length of the encoded graph and constructs the board in polynomial time.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.NQueensCompletion

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open Cslib.Complexity.PolynomialEncoding

private abbrev Square := ℕ × ℕ

private def diagonalSum (p : Square) : ℕ := p.1 + p.2

private def diagonalDiff (p : Square) : ℤ := (p.1 : ℤ) - p.2

private def Apart (p q : Square) : Prop :=
  p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧ diagonalSum p ≠ diagonalSum q ∧
    diagonalDiff p ≠ diagonalDiff q

private theorem apart_symm {p q : Square} (h : Apart p q) : Apart q p :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.symm⟩

private theorem not_attacks_iff (p q : Square) :
    ¬ Attacks p q ↔ p = q ∨ Apart p q := by
  classical
  by_cases h : p = q
  · simp [h, Attacks]
  · simp [Attacks, Apart, diagonalSum, diagonalDiff, h, not_or]

-- Doubling modulo the board size gives a complete placement. Its diagonal sums
-- are 0 or 2 modulo 3, so the swaps below can use sums congruent to 1.
private def boardSide (w : ℕ) : ℕ := 600 * w + 1

private def baseline (w x : ℕ) : ℕ :=
  if 2 * x < boardSide w then 2 * x else 2 * x - boardSide w

private theorem baseline_lt {w x : ℕ} (hx : x < boardSide w) :
    baseline w x < boardSide w := by
  unfold baseline
  split_ifs <;> omega

private theorem baseline_inj {w x z : ℕ} (h : baseline w x = baseline w z) : x = z := by
  unfold baseline boardSide at h
  split_ifs at h <;> omega

private theorem baseline_surj {w y : ℕ} (hy : y < boardSide w) :
    ∃ x < boardSide w, baseline w x = y := by
  by_cases h : y % 2 = 0
  · refine ⟨y / 2, by omega, ite_eq_left ?_ |>.trans ?_⟩ <;> omega
  · refine ⟨(y + boardSide w) / 2, by omega, ite_eq_right ?_ |>.trans ?_⟩
    · unfold boardSide at *
      omega
    · unfold boardSide
      omega

private theorem baseline_safe {w x z : ℕ} (hx : x < boardSide w) (hz : z < boardSide w)
    (h : x ≠ z) : Apart (x, baseline w x) (z, baseline w z) := by
  refine ⟨h, fun e => h (baseline_inj e), ?_, ?_⟩
  · unfold diagonalSum baseline boardSide
    dsimp only
    split_ifs <;> omega
  · unfold diagonalDiff baseline boardSide at *
    dsimp only
    split_ifs <;> omega

private theorem baseline_diagonals {w x : ℕ} (hx : x < boardSide w) :
    diagonalSum (x, baseline w x) % 3 ≠ 1 ∧
      -((300 * w : ℕ) : ℤ) ≤ diagonalDiff (x, baseline w x) ∧
      diagonalDiff (x, baseline w x) ≤ (300 * w : ℕ) := by
  unfold diagonalSum diagonalDiff baseline boardSide at *
  dsimp only
  split_ifs <;> omega

-- Low columns serve the free squares. The baseline partners of their high rows are high columns.
private def lowCol (a : ℕ) : ℕ := 6 * a + 2
private def highCol (w b : ℕ) : ℕ := 540 * w + 3 * b
private def highRow (w b : ℕ) : ℕ := 480 * w + 6 * b - 1

-- Each blocked sum has two baseline columns reserved for its swap.
private def blockLow (w s : ℕ) : ℕ := 60 * w + 12 * s + 2
private def blockHigh (w s : ℕ) : ℕ := 510 * w - 3 * s
private def blockRow (w s : ℕ) : ℕ := 420 * w - (6 * s + 1)

private def freeSquare (w a b : ℕ) : Square := (lowCol a, highRow w b)
private def parkedSquare (w a b : ℕ) : Square := (highCol w b, 2 * lowCol a)
private def forwardBlock (w s : ℕ) : Square := (blockLow w s, blockRow w s)
private def reverseBlock (w s : ℕ) : Square := (blockHigh w s, 2 * blockLow w s)

private theorem baseline_low {w a : ℕ} (ha : a < w) :
    baseline w (lowCol a) = 2 * lowCol a := by
  unfold baseline boardSide lowCol
  rw [ite_eq_left (by omega : 2 * (6 * a + 2) < 600 * w + 1)]

private theorem baseline_high {w b : ℕ} (hw : 0 < w) :
    baseline w (highCol w b) = highRow w b := by
  unfold baseline boardSide highCol highRow
  split_ifs <;> omega

private theorem baseline_blockLow {w s : ℕ} (hs : s < 2 * w) :
    baseline w (blockLow w s) = 2 * blockLow w s := by
  unfold baseline boardSide blockLow
  split_ifs <;> omega

private theorem baseline_blockHigh {w s : ℕ} (hs : s < 2 * w) :
    baseline w (blockHigh w s) = blockRow w s := by
  unfold baseline boardSide blockHigh blockRow
  split_ifs <;> omega

private theorem free_coordinates {w a b : ℕ} (ha : a < w) (hb : b < w) :
    (freeSquare w a b).1 < boardSide w ∧ (freeSquare w a b).2 < boardSide w ∧
      diagonalSum (freeSquare w a b) = 480 * w + 6 * (a + b) + 1 ∧
      diagonalDiff (freeSquare w a b) < -((366 * w : ℕ) : ℤ) := by
  unfold freeSquare lowCol highRow boardSide diagonalSum diagonalDiff
  dsimp only
  omega

private theorem parked_coordinates {w a b : ℕ} (ha : a < w) (hb : b < w) :
    (parkedSquare w a b).1 < boardSide w ∧ (parkedSquare w a b).2 < boardSide w ∧
      diagonalSum (parkedSquare w a b) % 3 = 1 ∧
      540 * w ≤ diagonalSum (parkedSquare w a b) ∧
      diagonalSum (parkedSquare w a b) < 555 * w ∧
      (528 * w : ℕ) < diagonalDiff (parkedSquare w a b) := by
  unfold parkedSquare lowCol highCol boardSide diagonalSum diagonalDiff
  dsimp only
  omega

private theorem forward_coordinates {w s : ℕ} (hs : s < 2 * w) :
    (forwardBlock w s).1 < boardSide w ∧ (forwardBlock w s).2 < boardSide w ∧
      diagonalSum (forwardBlock w s) = 480 * w + 6 * s + 1 ∧
      -((366 * w : ℕ) : ℤ) ≤ diagonalDiff (forwardBlock w s) ∧
      diagonalDiff (forwardBlock w s) < -((300 * w : ℕ) : ℤ) := by
  unfold forwardBlock blockLow blockRow boardSide diagonalSum diagonalDiff
  dsimp only
  omega

private theorem reverse_coordinates {w s : ℕ} (hs : s < 2 * w) :
    (reverseBlock w s).1 < boardSide w ∧ (reverseBlock w s).2 < boardSide w ∧
      diagonalSum (reverseBlock w s) % 3 = 1 ∧
      630 * w ≤ diagonalSum (reverseBlock w s) ∧
      (300 * w : ℕ) < diagonalDiff (reverseBlock w s) ∧
      diagonalDiff (reverseBlock w s) < (528 * w : ℕ) := by
  unfold reverseBlock blockLow blockHigh boardSide diagonalSum diagonalDiff
  dsimp only
  omega

private theorem forward_safe {w s t : ℕ} (_hs : s < 2 * w) (_ht : t < 2 * w) (h : s ≠ t) :
    Apart (forwardBlock w s) (forwardBlock w t) := by
  unfold Apart forwardBlock blockLow blockRow diagonalSum diagonalDiff
  dsimp only
  exact ⟨by omega, by omega, by omega, by omega⟩

private theorem reverse_safe {w s t : ℕ} (_hs : s < 2 * w) (_ht : t < 2 * w) (h : s ≠ t) :
    Apart (reverseBlock w s) (reverseBlock w t) := by
  unfold Apart reverseBlock blockLow blockHigh diagonalSum diagonalDiff
  dsimp only
  exact ⟨by omega, by omega, by omega, by omega⟩

-- The pair list gives an arbitrary correspondence between the open columns and open rows.
private abbrev Layout := ℕ × List Square × List ℕ

private structure LayoutOK (l : Layout) : Prop where
  width_pos : 0 < l.1
  pair_lt : ∀ p ∈ l.2.1, p.1 < l.1 ∧ p.2 < l.1
  block_lt : ∀ s ∈ l.2.2, s < 2 * l.1
  parked_apart : ∀ p ∈ l.2.1, ∀ q ∈ l.2.1, p ≠ q →
    Apart (parkedSquare l.1 p.1 p.2) (parkedSquare l.1 q.1 q.2)

private def usedBit (l : Layout) (x : ℕ) : Bool :=
  (l.2.1.any fun p => (x == lowCol p.1) || (x == highCol l.1 p.2)) ||
    (l.2.2.any fun s => (x == blockLow l.1 s) || (x == blockHigh l.1 s))

private def fixedBit (l : Layout) (p : Square) : Bool :=
  (!usedBit l p.1 && p.2 == baseline l.1 p.1) ||
    (l.2.1.any fun q => p == parkedSquare l.1 q.1 q.2) ||
    (l.2.2.any fun s => (p == forwardBlock l.1 s) || (p == reverseBlock l.1 s))

private def layoutBoard (l : Layout) : NQueensCompletionInstance :=
  (List.range (boardSide l.1)).map fun y =>
    (List.range (boardSide l.1)).map fun x => fixedBit l (x, y)

private inductive Fixed (l : Layout) : Square → Prop
  | base {x : ℕ} : x < boardSide l.1 → usedBit l x = false → Fixed l (x, baseline l.1 x)
  | parked {p : Square} : p ∈ l.2.1 → Fixed l (parkedSquare l.1 p.1 p.2)
  | forward {s : ℕ} : s ∈ l.2.2 → Fixed l (forwardBlock l.1 s)
  | reverse {s : ℕ} : s ∈ l.2.2 → Fixed l (reverseBlock l.1 s)

private inductive Open (l : Layout) : Square → Prop
  | square {p q : Square} : p ∈ l.2.1 → q ∈ l.2.1 → p.1 + q.2 ∉ l.2.2 →
    Open l (freeSquare l.1 p.1 q.2)

private theorem usedBit_spec (l : Layout) (x : ℕ) :
    usedBit l x = true ↔
      (∃ p ∈ l.2.1, x = lowCol p.1 ∨ x = highCol l.1 p.2) ∨
      (∃ s ∈ l.2.2, x = blockLow l.1 s ∨ x = blockHigh l.1 s) := by
  simp [usedBit, List.any_eq_true, Bool.or_eq_true, beq_iff_eq]

private theorem used_low {l : Layout} {p : Square} (h : p ∈ l.2.1) :
    usedBit l (lowCol p.1) = true :=
  (usedBit_spec _ _).2 (Or.inl ⟨p, h, Or.inl rfl⟩)

private theorem used_high {l : Layout} {p : Square} (h : p ∈ l.2.1) :
    usedBit l (highCol l.1 p.2) = true :=
  (usedBit_spec _ _).2 (Or.inl ⟨p, h, Or.inr rfl⟩)

private theorem used_blockLow {l : Layout} {s : ℕ} (h : s ∈ l.2.2) :
    usedBit l (blockLow l.1 s) = true :=
  (usedBit_spec _ _).2 (Or.inr ⟨s, h, Or.inl rfl⟩)

private theorem used_blockHigh {l : Layout} {s : ℕ} (h : s ∈ l.2.2) :
    usedBit l (blockHigh l.1 s) = true :=
  (usedBit_spec _ _).2 (Or.inr ⟨s, h, Or.inr rfl⟩)

private theorem size_layoutBoard (l : Layout) : size (layoutBoard l) = boardSide l.1 := by
  simp [size, layoutBoard]

private theorem placed_iff_fixed {l : Layout} {p : Square}
    (hx : p.1 < boardSide l.1) (hy : p.2 < boardSide l.1) :
    Placed (layoutBoard l) p ↔ Fixed l p := by
  obtain ⟨x, y⟩ := p
  unfold Placed layoutBoard
  rw [List.getD_eq_getElem _ ([] : List Bool) (by simpa using hy)]
  simp only [List.getElem_map, List.getElem_range]
  rw [List.getD_eq_getElem _ _ (by simpa using hx)]
  simp only [List.getElem_map, List.getElem_range, fixedBit, Bool.or_eq_true, Bool.and_eq_true,
    Bool.not_eq_true', List.any_eq_true, beq_iff_eq]
  constructor
  · rintro ((⟨hu, rfl⟩ | ⟨p, hp, he⟩) | ⟨s, hs, he | he⟩)
    · exact .base hx hu
    · exact he.symm ▸ Fixed.parked hp
    · exact he.symm ▸ Fixed.forward hs
    · exact he.symm ▸ Fixed.reverse hs
  · intro h
    cases h with
    | base _ hu => exact Or.inl (Or.inl ⟨hu, rfl⟩)
    | parked hp => exact Or.inl (Or.inr ⟨_, hp, rfl⟩)
    | forward hs => exact Or.inr ⟨_, hs, Or.inl rfl⟩
    | reverse hs => exact Or.inr ⟨_, hs, Or.inr rfl⟩

private theorem fixed_bounds {l : Layout} (hl : LayoutOK l) {p : Square} (h : Fixed l p) :
    p.1 < boardSide l.1 ∧ p.2 < boardSide l.1 := by
  cases h with
  | base hx _ => exact ⟨hx, baseline_lt hx⟩
  | parked hp =>
    have h := parked_coordinates (hl.pair_lt _ hp).1 (hl.pair_lt _ hp).2
    exact ⟨h.1, h.2.1⟩
  | forward hs =>
    have h := forward_coordinates (hl.block_lt _ hs)
    exact ⟨h.1, h.2.1⟩
  | reverse hs =>
    have h := reverse_coordinates (hl.block_lt _ hs)
    exact ⟨h.1, h.2.1⟩

private theorem apart_baseline {l : Layout} {x c z : ℕ}
    (hx : x < boardSide l.1) (hu : usedBit l x = false)
    (hc : usedBit l c = true) (hz : usedBit l z = true)
    (hs : diagonalSum (c, baseline l.1 z) % 3 = 1)
    (hd : diagonalDiff (c, baseline l.1 z) < -((300 * l.1 : ℕ) : ℤ) ∨
      (300 * l.1 : ℕ) < diagonalDiff (c, baseline l.1 z)) :
    Apart (x, baseline l.1 x) (c, baseline l.1 z) := by
  have hb := baseline_diagonals hx
  refine ⟨fun e => by cases e; simp_all,
    fun e => by cases baseline_inj e; simp_all, fun e => hb.1 ((congrArg (· % 3) e).trans hs), ?_⟩
  rcases hd with hd | hd <;> omega

private theorem baseline_parked_apart {l : Layout} (hl : LayoutOK l) {x : ℕ} {p : Square}
    (hx : x < boardSide l.1) (hu : usedBit l x = false) (hp : p ∈ l.2.1) :
    Apart (x, baseline l.1 x) (parkedSquare l.1 p.1 p.2) := by
  obtain ⟨ha, hb⟩ := hl.pair_lt _ hp
  obtain ⟨_, _, hs, _, _, hd⟩ := parked_coordinates ha hb
  unfold parkedSquare at *
  rw [← baseline_low ha] at hs hd ⊢
  exact apart_baseline hx hu (used_high hp) (used_low hp) hs (Or.inr (by omega))

private theorem baseline_forward_apart {l : Layout} (hl : LayoutOK l) {x s : ℕ}
    (hx : x < boardSide l.1) (hu : usedBit l x = false) (hs : s ∈ l.2.2) :
    Apart (x, baseline l.1 x) (forwardBlock l.1 s) := by
  have hi := hl.block_lt _ hs
  obtain ⟨_, _, hsum, _, hd⟩ := forward_coordinates hi
  unfold forwardBlock at *
  rw [← baseline_blockHigh hi] at hsum hd ⊢
  exact apart_baseline hx hu (used_blockLow hs) (used_blockHigh hs) (by omega) (Or.inl hd)

private theorem baseline_reverse_apart {l : Layout} (hl : LayoutOK l) {x s : ℕ}
    (hx : x < boardSide l.1) (hu : usedBit l x = false) (hs : s ∈ l.2.2) :
    Apart (x, baseline l.1 x) (reverseBlock l.1 s) := by
  have hi := hl.block_lt _ hs
  obtain ⟨_, _, hsum, _, hd, _⟩ := reverse_coordinates hi
  unfold reverseBlock at *
  rw [← baseline_blockLow hi] at hsum hd ⊢
  exact apart_baseline hx hu (used_blockHigh hs) (used_blockLow hs) hsum (Or.inr hd)

private theorem fixed_safe {l : Layout} (hl : LayoutOK l) {p q : Square}
    (hp : Fixed l p) (hq : Fixed l q) : ¬ Attacks p q := by
  rw [not_attacks_iff]
  cases hp with
  | @base x hx hu =>
    cases hq with
    | @base z hz _ =>
      by_cases h : x = z
      · subst z; exact Or.inl rfl
      · exact Or.inr (baseline_safe hx hz h)
    | parked hq => exact Or.inr (baseline_parked_apart hl hx hu hq)
    | forward hq => exact Or.inr (baseline_forward_apart hl hx hu hq)
    | reverse hq => exact Or.inr (baseline_reverse_apart hl hx hu hq)
  | @parked p hp =>
    cases hq with
    | base hz hu => exact Or.inr (apart_symm (baseline_parked_apart hl hz hu hp))
    | @parked q hq =>
      by_cases h : p = q
      · subst q; exact Or.inl rfl
      · exact Or.inr (hl.parked_apart p hp q hq h)
    | @forward s hs =>
      obtain ⟨ha, hb⟩ := hl.pair_lt p hp
      have ht := hl.block_lt s hs
      right
      unfold Apart parkedSquare forwardBlock lowCol highCol blockLow blockRow
        diagonalSum diagonalDiff
      dsimp only
      exact ⟨by omega, by omega, by omega, by omega⟩
    | @reverse s hs =>
      obtain ⟨ha, hb⟩ := hl.pair_lt p hp
      have ht := hl.block_lt s hs
      right
      unfold Apart parkedSquare reverseBlock lowCol highCol blockLow blockHigh
        diagonalSum diagonalDiff
      dsimp only
      exact ⟨by omega, by omega, by omega, by omega⟩
  | @forward s hs =>
    cases hq with
    | base hz hu => exact Or.inr (apart_symm (baseline_forward_apart hl hz hu hs))
    | @parked p hp =>
      obtain ⟨ha, hb⟩ := hl.pair_lt p hp
      have ht := hl.block_lt s hs
      right
      unfold Apart parkedSquare forwardBlock lowCol highCol blockLow blockRow
        diagonalSum diagonalDiff
      dsimp only
      exact ⟨by omega, by omega, by omega, by omega⟩
    | @forward t ht =>
      by_cases h : s = t
      · subst t; exact Or.inl rfl
      · exact Or.inr (forward_safe (hl.block_lt s hs) (hl.block_lt t ht) h)
    | @reverse t ht =>
      have hi := hl.block_lt s hs
      have hj := hl.block_lt t ht
      right
      unfold Apart forwardBlock reverseBlock blockLow blockHigh blockRow diagonalSum diagonalDiff
      dsimp only
      exact ⟨by omega, by omega, by omega, by omega⟩
  | @reverse s hs =>
    cases hq with
    | base hz hu => exact Or.inr (apart_symm (baseline_reverse_apart hl hz hu hs))
    | @parked p hp =>
      obtain ⟨ha, hb⟩ := hl.pair_lt p hp
      have ht := hl.block_lt s hs
      right
      unfold Apart parkedSquare reverseBlock lowCol highCol blockLow blockHigh
        diagonalSum diagonalDiff
      dsimp only
      exact ⟨by omega, by omega, by omega, by omega⟩
    | @forward t ht =>
      have hi := hl.block_lt s hs
      have hj := hl.block_lt t ht
      right
      unfold Apart forwardBlock reverseBlock blockLow blockHigh blockRow diagonalSum diagonalDiff
      dsimp only
      exact ⟨by omega, by omega, by omega, by omega⟩
    | @reverse t ht =>
      by_cases h : s = t
      · subst t; exact Or.inl rfl
      · exact Or.inr (reverse_safe (hl.block_lt s hs) (hl.block_lt t ht) h)

private theorem open_fixed_apart {l : Layout} (hl : LayoutOK l) {r p : Square}
    (hr : Open l r) (hp : Fixed l p) : Apart r p := by
  cases hr with
  | @square a b ha hb hab =>
    have h₁ := (hl.pair_lt a ha).1
    have h₂ := (hl.pair_lt b hb).2
    cases hp with
    | @base x hx hu =>
      apply apart_symm
      obtain ⟨_, _, hs, hd⟩ := free_coordinates h₁ h₂
      unfold freeSquare at *
      rw [← baseline_high hl.width_pos] at hs hd ⊢
      exact apart_baseline hx hu (used_low ha) (used_high hb) (by omega) (Or.inl (by omega))
    | @parked p hp =>
      obtain ⟨hc, hd⟩ := hl.pair_lt p hp
      unfold Apart freeSquare parkedSquare lowCol highRow highCol diagonalSum diagonalDiff
      dsimp only
      exact ⟨by omega, by omega, by omega, by omega⟩
    | @forward s hs =>
      have hi := hl.block_lt s hs
      have hne : a.1 + b.2 ≠ s := fun e => hab (e.symm ▸ hs)
      unfold Apart freeSquare forwardBlock lowCol highRow blockLow blockRow diagonalSum diagonalDiff
      dsimp only
      exact ⟨by omega, by omega, by omega, by omega⟩
    | @reverse s hs =>
      have hi := hl.block_lt s hs
      unfold Apart freeSquare reverseBlock lowCol highRow blockLow blockHigh
        diagonalSum diagonalDiff
      dsimp only
      exact ⟨by omega, by omega, by omega, by omega⟩

private theorem open_bounds {l : Layout} (hl : LayoutOK l) {p : Square} (hp : Open l p) :
    p.1 < boardSide l.1 ∧ p.2 < boardSide l.1 := by
  cases hp with
  | @square a b ha hb _ =>
    obtain ⟨hx, hy, _⟩ := free_coordinates (hl.pair_lt a ha).1 (hl.pair_lt b hb).2
    exact ⟨hx, hy⟩

private theorem fixed_or_open_col {l : Layout} {x : ℕ} (hx : x < boardSide l.1) :
    (∃ y, Fixed l (x, y)) ∨ (∃ p ∈ l.2.1, x = lowCol p.1) := by
  cases hu : usedBit l x with
  | false => exact Or.inl ⟨_, Fixed.base hx hu⟩
  | true =>
    rcases (usedBit_spec l x).1 hu with ⟨p, hp, rfl | rfl⟩ | ⟨s, hs, rfl | rfl⟩
    · exact Or.inr ⟨p, hp, rfl⟩
    · exact Or.inl ⟨_, Fixed.parked hp⟩
    · exact Or.inl ⟨_, Fixed.forward hs⟩
    · exact Or.inl ⟨_, Fixed.reverse hs⟩

private theorem fixed_or_open_row {l : Layout} (hl : LayoutOK l) {y : ℕ}
    (hy : y < boardSide l.1) :
    (∃ x, Fixed l (x, y)) ∨ (∃ p ∈ l.2.1, y = highRow l.1 p.2) := by
  obtain ⟨x, hx, rfl⟩ := baseline_surj hy
  cases hu : usedBit l x with
  | false => exact Or.inl ⟨_, Fixed.base hx hu⟩
  | true =>
    rcases (usedBit_spec l x).1 hu with ⟨p, hp, rfl | rfl⟩ | ⟨s, hs, rfl | rfl⟩
    · rw [baseline_low (hl.pair_lt p hp).1]
      exact Or.inl ⟨_, Fixed.parked hp⟩
    · rw [baseline_high hl.width_pos]
      exact Or.inr ⟨p, hp, rfl⟩
    · rw [baseline_blockLow (hl.block_lt s hs)]
      exact Or.inl ⟨_, Fixed.reverse hs⟩
    · rw [baseline_blockHigh (hl.block_lt s hs)]
      exact Or.inl ⟨_, Fixed.forward hs⟩

private theorem open_of_unfixed {l : Layout} (hl : LayoutOK l) {p : Square}
    (hx : p.1 < boardSide l.1) (hy : p.2 < boardSide l.1) (hn : ¬ Fixed l p)
    (hsafe : ∀ q, Fixed l q → ¬ Attacks p q) :
    Open l p := by
  obtain ⟨x, y⟩ := p
  have apart (q : Square) (hq : Fixed l q) : Apart (x, y) q :=
    ((not_attacks_iff _ _).1 (hsafe q hq)).resolve_left (fun e => hn (e.symm ▸ hq))
  rcases fixed_or_open_col hx with ⟨_, h⟩ | ⟨a, ha, rfl⟩
  · exact False.elim ((apart _ h).1 rfl)
  rcases fixed_or_open_row hl hy with ⟨_, h⟩ | ⟨b, hb, rfl⟩
  · exact False.elim ((apart _ h).2.1 rfl)
  refine Open.square ha hb fun h => ?_
  have he := (free_coordinates (hl.pair_lt a ha).1 (hl.pair_lt b hb).2).2.2.1
  have hf := (forward_coordinates (hl.block_lt _ h)).2.2.1
  exact (apart _ (Fixed.forward h)).2.2.1 (he.trans hf.symm)

private theorem layout_wellFormed {l : Layout} (hl : LayoutOK l) :
    WellFormed (layoutBoard l) := by
  rw [WellFormed, size_layoutBoard]
  refine ⟨by simp [boardSide], ?_, ?_, ?_⟩
  · intro row hr
    obtain ⟨y, _, rfl⟩ := List.mem_map.1 hr
    simp
  · intro y hy x hx z hz h₁ h₂
    rcases (not_attacks_iff _ _).1
      (fixed_safe hl ((placed_iff_fixed hx hy).1 h₁) ((placed_iff_fixed hz hy).1 h₂)) with h | h
    · exact congrArg Prod.fst h
    · exact (h.2.1 rfl).elim
  · intro x hx y hy z hz h₁ h₂
    rcases (not_attacks_iff _ _).1
      (fixed_safe hl ((placed_iff_fixed hx hy).1 h₁) ((placed_iff_fixed hx hz).1 h₂)) with h | h
    · exact congrArg Prod.snd h
    · exact (h.1 rfl).elim

private theorem image_eq_range {S : Finset Square} {f : Square → ℕ} {n : ℕ}
    (hb : ∀ p ∈ S, f p < n) (hi : Set.InjOn f S) (hc : S.card = n) :
    S.image f = Finset.range n := by
  apply Finset.eq_of_subset_of_card_le
  · intro i hi
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hi
    exact Finset.mem_range.2 (hb p hp)
  · rw [Finset.card_image_of_injOn hi, hc, Finset.card_range]

private structure OpenMatching (l : Layout) (S : Finset Square) : Prop where
  open_square : ∀ q ∈ S, Open l q
  safe : ∀ p ∈ S, ∀ q ∈ S, ¬ Attacks p q
  column : ∀ p ∈ l.2.1, ∃ y, (lowCol p.1, y) ∈ S
  row : ∀ p ∈ l.2.1, ∃ x, (x, highRow l.1 p.2) ∈ S

private theorem layout_feasible {l : Layout} (hl : LayoutOK l) :
    NQueensCompletionFeasible (layoutBoard l) ↔ ∃ S, OpenMatching l S := by
  classical
  unfold NQueensCompletionFeasible
  rw [size_layoutBoard]
  constructor
  · rintro ⟨T, hb, hc, hsafe, hcover⟩
    have present (p : Square) (hp : Fixed l p) : p ∈ T := by
      have h := fixed_bounds hl hp
      exact hcover p.1 h.1 p.2 h.2 ((placed_iff_fixed h.1 h.2).2 hp)
    let S := T.filter fun q => ¬ Fixed l q
    have hopen (q : Square) (hq : q ∈ S) : Open l q := by
      obtain ⟨hm, hf⟩ := Finset.mem_filter.1 hq
      exact open_of_unfixed hl (hb _ hm).1 (hb _ hm).2 hf
        (fun p hp => hsafe _ hm _ (present p hp))
    have hcol := image_eq_range (fun p hp => (hb p hp).1)
      (f := Prod.fst) (fun p hp q hq he =>
        ((not_attacks_iff _ _).1 (hsafe p hp q hq)).resolve_right fun h => h.1 he) hc
    have hrow := image_eq_range (fun p hp => (hb p hp).2)
      (f := Prod.snd) (fun p hp q hq he =>
        ((not_attacks_iff _ _).1 (hsafe p hp q hq)).resolve_right fun h => h.2.1 he) hc
    refine ⟨S, hopen, fun p hp q hq =>
      hsafe p (Finset.mem_filter.1 hp).1 q (Finset.mem_filter.1 hq).1, ?_, ?_⟩
    · intro p hp
      have hx : lowCol p.1 < boardSide l.1 := by
        have h := (hl.pair_lt p hp).1
        unfold lowCol boardSide
        omega
      obtain ⟨⟨x,y⟩, hmem, rfl⟩ := Finset.mem_image.1 (hcol ▸ Finset.mem_range.2 hx)
      refine ⟨y, Finset.mem_filter.2 ⟨hmem, ?_⟩⟩
      intro hf
      have h := (hl.pair_lt p hp).1
      generalize e : (lowCol p.1, y) = q at hf
      have he := congrArg Prod.fst e
      cases hf with
      | base _ hu =>
        dsimp only at he
        rw [← he, used_low hp] at hu
        contradiction
      | parked hq =>
        have hq := (hl.pair_lt _ hq).2
        simp only [parkedSquare, highCol, lowCol] at he
        omega
      | forward hs =>
        have hs := hl.block_lt _ hs
        simp only [forwardBlock, blockLow, lowCol] at he
        omega
      | reverse hs =>
        have hs := hl.block_lt _ hs
        simp only [reverseBlock, blockHigh, lowCol] at he
        omega
    · intro p hp
      have hy : highRow l.1 p.2 < boardSide l.1 :=
        (free_coordinates (hl.pair_lt p hp).1 (hl.pair_lt p hp).2).2.1
      obtain ⟨⟨x,y⟩, hmem, rfl⟩ := Finset.mem_image.1 (hrow ▸ Finset.mem_range.2 hy)
      refine ⟨x, Finset.mem_filter.2 ⟨hmem, ?_⟩⟩
      intro hf
      have h := (hl.pair_lt p hp).2
      generalize e : (x, highRow l.1 p.2) = q at hf
      have he := congrArg Prod.snd e
      cases hf with
      | base _ hu =>
        change highRow l.1 p.2 = _ at he
        rw [← baseline_high hl.width_pos] at he
        rw [← baseline_inj he, used_high hp] at hu
        contradiction
      | parked hq =>
        have hq := (hl.pair_lt _ hq).1
        simp only [parkedSquare, highRow, lowCol] at he
        omega
      | forward hs =>
        have hs := hl.block_lt _ hs
        simp only [forwardBlock, blockRow, highRow] at he
        omega
      | reverse hs =>
        have hs := hl.block_lt _ hs
        simp only [reverseBlock, blockLow, highRow] at he
        omega
  · rintro ⟨S, hs⟩
    let P := ((Finset.range (boardSide l.1)).product
      (Finset.range (boardSide l.1))).filter (Fixed l)
    have hP (q : Square) : q ∈ P ↔ Fixed l q := by
      obtain ⟨a, b⟩ := q
      have hb := fixed_bounds hl (p := (a, b))
      simp only [P, Finset.mem_filter]
      exact ⟨And.right, fun h => ⟨Finset.mem_product.2
        ⟨Finset.mem_range.2 (hb h).1, Finset.mem_range.2 (hb h).2⟩, h⟩⟩
    let T := S ∪ P
    have hb (q : Square) (hq : q ∈ T) : q.1 < boardSide l.1 ∧ q.2 < boardSide l.1 := by
      rcases Finset.mem_union.1 hq with h | h
      · exact open_bounds hl (hs.open_square _ h)
      · exact fixed_bounds hl ((hP _).1 h)
    have hsafe (p : Square) (hp : p ∈ T) (q : Square) (hq : q ∈ T) : ¬ Attacks p q := by
      rcases Finset.mem_union.1 hp with hp | hp <;> rcases Finset.mem_union.1 hq with hq | hq
      · exact hs.safe _ hp _ hq
      · exact (not_attacks_iff _ _).2 (Or.inr (open_fixed_apart hl (hs.open_square _ hp)
          ((hP _).1 hq)))
      · exact (not_attacks_iff _ _).2 (Or.inr (apart_symm (open_fixed_apart hl (hs.open_square _ hq)
          ((hP _).1 hp))))
      · exact fixed_safe hl ((hP _).1 hp) ((hP _).1 hq)
    have hImg : T.image Prod.fst = Finset.range (boardSide l.1) := by
      ext x
      simp only [Finset.mem_image, Finset.mem_range]
      refine ⟨fun ⟨p, hp, e⟩ => e ▸ (hb p hp).1, fun hx => ?_⟩
      rcases fixed_or_open_col (l := l) hx with ⟨y, hy⟩ | ⟨p, hp, rfl⟩
      · exact ⟨(x,y), Finset.mem_union_right _ ((hP _).2 hy), rfl⟩
      · obtain ⟨y, hy⟩ := hs.column p hp
        exact ⟨(lowCol p.1,y), Finset.mem_union_left _ hy, rfl⟩
    refine ⟨T, hb, ?_, hsafe, fun x hx y hy h =>
      Finset.mem_union_right _ ((hP _).2 ((placed_iff_fixed hx hy).1 h))⟩
    rw [← Finset.card_range (boardSide l.1), ← hImg, Finset.card_image_of_injOn]
    intro p hp q hq he
    exact ((not_attacks_iff _ _).1 (hsafe p hp q hq)).resolve_right fun h => h.1 he

-- Each vertex has a central position and three branches. A forward matching edge
-- on an incident branch shares a sum-diagonal with the corresponding edge of its neighbor.
private abbrev GraphData := List Bool × List Square

private def stride (m : ℕ) : ℕ := 3 * (m + 1) + 1
private def count (g : GraphData) : ℕ := g.1.length * stride g.2.length
private def vertex (m i : ℕ) : ℕ := i / stride m
private def offset (m i : ℕ) : ℕ := i % stride m
private def edgeIndex (m i : ℕ) : ℕ := (offset m i - 1) % (m + 1)
private def branch (m i : ℕ) : ℕ := (offset m i - 1) / (m + 1)
private def center (m u : ℕ) : ℕ := u * stride m
private def slot (m u k j : ℕ) : ℕ := center m u + (k * (m + 1) + j + 1)

private def allowed (m r c : ℕ) : Bool :=
  if offset m r = 0 then
    (List.range 3).any fun k => c == slot m (vertex m r) k 0
  else
    (c == r) || (c == (if edgeIndex m r = m then center m (vertex m r) else r + 1))

private def marked (g : GraphData) (r : ℕ) : Bool :=
  let m := g.2.length
  let e := g.2.getD (edgeIndex m r) (0, 0)
  (0 < offset m r) && (edgeIndex m r < m) &&
    ((vertex m r == e.1) || (vertex m r == e.2))

private def rowLabel (g : GraphData) (r : ℕ) : ℕ :=
  let m := g.2.length
  if marked g r then 3 * edgeIndex m r + branch m r + 1 else 3 * m + r + 1

-- Column codes record both c and c², so their pairwise sums determine unordered pairs.
-- Subtracting the next column code in each row makes a forward step have sum exactly
-- labelBase times the row label. Only the two ends of a marked edge can share that label.
private def digitBase (g : GraphData) : ℕ := 10 * (count g + 1)

private def colCode (g : GraphData) (c : ℕ) : ℕ := digitBase g * c * c + c
private def labelBase (g : GraphData) : ℕ := 10 * (colCode g (count g) + 1)
private def rowCode (g : GraphData) (r : ℕ) : ℕ :=
  labelBase g * rowLabel g r - colCode g (r + 1)

private def width (g : GraphData) : ℕ := labelBase g * (3 * g.2.length + count g + 1)

private def indexPairs (g : GraphData) : List Square :=
  (List.range (count g)).map fun i => (colCode g i, rowCode g i)

private def allowedSums (g : GraphData) : List ℕ :=
  (List.range (count g)).flatMap fun r =>
    ((List.range (count g)).flatMap fun c =>
      if allowed g.2.length r c then [colCode g c + rowCode g r] else [])

private def graphLayout (g : GraphData) : Layout :=
  (width g, indexPairs g, (List.range (2 * width g)).filter fun s => !((allowedSums g).contains s))

private theorem stride_pos (m : ℕ) : 0 < stride m := by simp [stride]

private theorem offset_lt (m i : ℕ) : offset m i < stride m :=
  Nat.mod_lt _ (stride_pos m)

private theorem vertex_offset (m i : ℕ) : center m (vertex m i) + offset m i = i := by
  simpa only [center, vertex, offset, Nat.mul_comm, Nat.add_comm] using
    Nat.mod_add_div i (stride m)

private theorem center_parts (m u : ℕ) :
    vertex m (center m u) = u ∧ offset m (center m u) = 0 := by
  simp [center, vertex, offset, stride_pos]

private theorem mul_add_parts {d u t : ℕ} (hd : 0 < d) (ht : t < d) :
    (u * d + t) / d = u ∧ (u * d + t) % d = t := by
  rw [Nat.mul_comm u d, Nat.mul_add_div hd, Nat.div_eq_of_lt ht, Nat.add_zero,
    Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt ht]
  exact ⟨rfl, rfl⟩

private theorem slot_parts {m u k j : ℕ} (hk : k < 3) (hj : j ≤ m) :
    vertex m (slot m u k j) = u ∧ offset m (slot m u k j) ≠ 0 ∧
      branch m (slot m u k j) = k ∧ edgeIndex m (slot m u k j) = j := by
  have hk' := Nat.mul_le_mul_right (m + 1) (by omega : k ≤ 2)
  have h := mul_add_parts (u := u) (stride_pos m)
    (show k * (m + 1) + j + 1 < stride m by unfold stride; omega)
  have hj' := mul_add_parts (u := k) (by omega : 0 < m + 1) (by omega : j < m + 1)
  refine ⟨h.1, ?_, ?_, ?_⟩
  · rw [show offset m (slot m u k j) = k * (m + 1) + j + 1 from h.2]; omega
  · simp only [branch, show offset m (slot m u k j) = k * (m + 1) + j + 1 from h.2,
      Nat.add_sub_cancel]; exact hj'.1
  · simp only [edgeIndex, show offset m (slot m u k j) = k * (m + 1) + j + 1 from h.2,
      Nat.add_sub_cancel]; exact hj'.2

private theorem edgeIndex_le (m i : ℕ) : edgeIndex m i ≤ m :=
  Nat.lt_succ_iff.mp (Nat.mod_lt _ (Nat.succ_pos m))

private theorem branch_lt (m i : ℕ) : branch m i < 3 := by
  apply (Nat.div_lt_iff_lt_mul (Nat.succ_pos m)).2
  have h := offset_lt m i
  unfold stride at h
  omega

private theorem slot_eq {m i : ℕ} (h : offset m i ≠ 0) :
    slot m (vertex m i) (branch m i) (edgeIndex m i) = i := by
  have hm := Nat.mod_add_div (offset m i - 1) (m + 1)
  have hv := vertex_offset m i
  unfold slot
  unfold branch edgeIndex
  rw [Nat.mul_comm ((offset m i - 1) / (m + 1)) (m + 1)]
  omega

private theorem vertex_lt {g : GraphData} {i : ℕ} (hi : i < count g) :
    vertex g.2.length i < g.1.length :=
  (Nat.div_lt_iff_lt_mul (stride_pos _)).2 hi

private theorem center_lt {g : GraphData} {u : ℕ} (hu : u < g.1.length) :
    center g.2.length u < count g :=
  Nat.mul_lt_mul_of_pos_right hu (stride_pos _)

private theorem slot_lt {g : GraphData} {u k j : ℕ} (hu : u < g.1.length)
    (hk : k < 3) (hj : j ≤ g.2.length) : slot g.2.length u k j < count g := by
  have h := (slot_parts (u := u) hk hj).1
  have hh : vertex g.2.length (slot g.2.length u k j) < g.1.length := by rw [h]; exact hu
  exact (Nat.div_lt_iff_lt_mul (stride_pos _)).1 hh

private theorem slot_succ (m u k j : ℕ) : slot m u k (j + 1) = slot m u k j + 1 := by
  unfold slot
  omega

private theorem allowed_center (m u c : ℕ) : allowed m (center m u) c = true ↔
    ∃ k < 3, c = slot m u k 0 := by
  simp [allowed, (center_parts m u).1, (center_parts m u).2, List.any_eq_true, beq_iff_eq]

private theorem allowed_slot {m u k j c : ℕ} (hk : k < 3) (hj : j ≤ m) :
    allowed m (slot m u k j) c = true ↔
      c = slot m u k j ∨ c = (if j = m then center m u else slot m u k (j + 1)) := by
  obtain ⟨hv, ho, _, he⟩ := slot_parts (u := u) hk hj
  simp [allowed, hv, ho, he, slot_succ, Bool.or_eq_true, beq_iff_eq]

private theorem allowed_vertex {m r c : ℕ} (h : allowed m r c = true) :
    vertex m r = vertex m c := by
  by_cases hz : offset m r = 0
  · have hcen : r = center m (vertex m r) := by have := vertex_offset m r; omega
    rw [hcen] at h
    obtain ⟨k, hk, rfl⟩ := (allowed_center _ _ _).1 h
    exact ((slot_parts (j := 0) hk (Nat.zero_le _)).1).symm
  · have hr := slot_eq hz
    rw [← hr] at h
    rcases (allowed_slot (branch_lt m r) (edgeIndex_le m r)).1 h with he | he
    · rw [he, hr]
    · rw [he]
      split_ifs with hj
      · exact ((center_parts _ _).1).symm
      · exact ((slot_parts (branch_lt m r) (by have := edgeIndex_le m r; omega)).1).symm

private theorem marked_spec {g : GraphData} {r : ℕ} :
    marked g r = true ↔ 0 < offset g.2.length r ∧ edgeIndex g.2.length r < g.2.length ∧
      (vertex g.2.length r = (g.2.getD (edgeIndex g.2.length r) (0,0)).1 ∨
       vertex g.2.length r = (g.2.getD (edgeIndex g.2.length r) (0,0)).2) := by
  simp [marked, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, and_assoc]

private theorem label_bounds {g : GraphData} {r : ℕ} :
    0 < rowLabel g r ∧ rowLabel g r ≤ 3 * g.2.length + r + 1 := by
  simp only [rowLabel]
  split_ifs with hm
  · have hh := (marked_spec.1 hm).2.1
    have hb := branch_lt g.2.length r
    omega
  · omega

private theorem same_label {g : GraphData} {r t : ℕ} (hne : r ≠ t)
    (h : rowLabel g r = rowLabel g t) :
    marked g r = true ∧ marked g t = true ∧
      edgeIndex g.2.length r = edgeIndex g.2.length t ∧
      branch g.2.length r = branch g.2.length t := by
  have hr := branch_lt g.2.length r
  have ht := branch_lt g.2.length t
  simp only [rowLabel] at h
  split_ifs at h with h₁ h₂ h₂
  · exact ⟨h₁, h₂, by omega, by omega⟩
  · have := (marked_spec.1 h₁).2.1
    omega
  · have := (marked_spec.1 h₂).2.1
    omega
  · omega

private theorem marked_succ_vertex {g : GraphData} {r : ℕ} (h : marked g r = true) :
    vertex g.2.length (r + 1) = vertex g.2.length r := by
  obtain ⟨ho, he, _⟩ := marked_spec.1 h
  have hs := slot_eq (Nat.ne_of_gt ho)
  have hs' := (slot_succ g.2.length (vertex g.2.length r) _ _).trans
    (congrArg (· + 1) hs)
  rw [← hs']
  have hb : edgeIndex g.2.length r + 1 ≤ g.2.length := by omega
  exact (slot_parts (branch_lt g.2.length r) hb).1

private theorem same_label_distinct_vertex {g : GraphData} {r t : ℕ} (hne : r ≠ t)
    (h : rowLabel g r = rowLabel g t) : vertex g.2.length r ≠ vertex g.2.length t := by
  obtain ⟨hr, ht, he, hc⟩ := same_label hne h
  intro hv
  apply hne
  rw [← slot_eq (Nat.ne_of_gt (marked_spec.1 hr).1), hv, he, hc,
    slot_eq (Nat.ne_of_gt (marked_spec.1 ht).1)]

private theorem digits_unique {B q q' a b : ℤ} (hB : 0 ≤ B)
    (hlo : -B < a - b) (hhi : a - b < B) (h : B * q + a = B * q' + b) :
    q = q' ∧ a = b := by
  have hq : q = q' := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with hh | hh
    · have hm := mul_le_mul_of_nonneg_left (show q + 1 ≤ q' by omega) hB
      rw [mul_add, mul_one] at hm
      omega
    · have hm := mul_le_mul_of_nonneg_left (show q' + 1 ≤ q by omega) hB
      rw [mul_add, mul_one] at hm
      omega
  exact ⟨hq, by rw [hq] at h; omega⟩

private theorem colCode_strict (g : GraphData) : StrictMono (colCode g) := by
  intro i j h
  unfold colCode
  exact Nat.add_lt_add_of_le_of_lt (by gcongr) h

private theorem colCode_le {g : GraphData} {c : ℕ} (hc : c ≤ count g) :
    colCode g c ≤ colCode g (count g) :=
  (colCode_strict g).monotone hc

private theorem cast_rowCode {g : GraphData} {r : ℕ} (h : r < count g) :
    (rowCode g r : ℤ) = (labelBase g : ℤ) * rowLabel g r - colCode g (r + 1) := by
  have hc := colCode_le (g := g) (c := r + 1) (by omega)
  have h₀ : colCode g (count g) ≤ labelBase g := by unfold labelBase; omega
  have h₁ := Nat.mul_le_mul_left (labelBase g) (label_bounds (g := g) (r := r)).1
  simp only [Nat.mul_one] at h₁
  rw [rowCode, Int.ofNat_sub (hc.trans (h₀.trans h₁)), Nat.cast_mul]

private theorem rowCode_lt {g : GraphData} {r : ℕ} (hr : r < count g) :
    rowCode g r < width g := by
  have hp : 0 < labelBase g := by unfold labelBase; omega
  have h := (label_bounds (g := g) (r := r)).2
  have hh := Nat.mul_lt_mul_of_pos_left
    (show rowLabel g r < 3 * g.2.length + count g + 1 by omega) hp
  unfold rowCode width
  exact (Nat.sub_le _ _).trans_lt hh

private theorem colCode_lt {g : GraphData} {c : ℕ} (hc : c < count g) :
    colCode g c < width g := by
  have h := colCode_le (g := g) (c := c) (Nat.le_of_lt hc)
  have h₀ : colCode g (count g) < labelBase g := by unfold labelBase; omega
  have h₁ := Nat.mul_le_mul_left (labelBase g)
    (show 1 ≤ 3 * g.2.length + count g + 1 by omega)
  exact (h.trans_lt h₀).trans_le (by simpa only [Nat.mul_one, width] using h₁)

private theorem colCode_pair {g : GraphData} {a b c d : ℕ}
    (ha : a ≤ count g) (hb : b ≤ count g) (hc : c ≤ count g) (hd : d ≤ count g)
    (h : (colCode g a : ℤ) + colCode g b = colCode g c + colCode g d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  unfold colCode at h
  push_cast at h
  have he : (digitBase g : ℤ) * ((a : ℤ)^2 + (b : ℤ)^2) + (a + b) =
      (digitBase g : ℤ) * ((c : ℤ)^2 + (d : ℤ)^2) + (c + d) := by
    linear_combination h
  have hb0 : (digitBase g : ℤ) = 10 * ((count g : ℤ) + 1) := by
    simp [digitBase]
  obtain ⟨hsq, hsum⟩ := digits_unique (Nat.cast_nonneg _) (by rw [hb0]; omega)
    (by rw [hb0]; omega) he
  have hprod : (a : ℤ) * b = (c : ℤ) * d := by
    nlinarith only [hsq, congrArg (fun x : ℤ => x^2) hsum]
  have hfactor : ((a : ℤ) - c) * ((a : ℤ) - d) = 0 := by
    nlinarith only [hprod, congrArg (fun x : ℤ => (a : ℤ) * x) hsum]
  rcases mul_eq_zero.mp hfactor with h | h
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩

private theorem rowCode_digits {g : GraphData} {r t : ℕ} (hr : r < count g) (ht : t < count g)
    {x y : ℤ} (hx : -4 * (colCode g (count g) : ℤ) ≤ x ∧ x ≤ 4 * (colCode g (count g) : ℤ))
    (hy : -4 * (colCode g (count g) : ℤ) ≤ y ∧ y ≤ 4 * (colCode g (count g) : ℤ))
    (he : (rowCode g r : ℤ) + x = (rowCode g t : ℤ) + y) :
    rowLabel g r = rowLabel g t ∧ x - colCode g (r + 1) = y - colCode g (t + 1) := by
  have hcr : (colCode g (r + 1) : ℤ) ≤ colCode g (count g) := by
    exact_mod_cast colCode_le (g := g) (c := r + 1) (by omega)
  have hct : (colCode g (t + 1) : ℤ) ≤ colCode g (count g) := by
    exact_mod_cast colCode_le (g := g) (c := t + 1) (by omega)
  rw [cast_rowCode hr, cast_rowCode ht] at he
  have hB : (labelBase g : ℤ) = 10 * ((colCode g (count g) : ℤ) + 1) := by
    simp [labelBase]
  have h := digits_unique (B := (labelBase g : ℤ))
    (a := x - colCode g (r + 1)) (b := y - colCode g (t + 1))
    (Nat.cast_nonneg _) (by rw [hB]; omega) (by rw [hB]; omega)
    (by omega : (labelBase g : ℤ) * rowLabel g r + _ =
      (labelBase g : ℤ) * rowLabel g t + _)
  exact ⟨by exact_mod_cast h.1, h.2⟩

private theorem partner_inj {g : GraphData} {r t : ℕ} (hr : r < count g) (ht : t < count g)
    {k : ℤ} (hk : k = 0 ∨ k = 4 ∨ k = -4)
    (he : (rowCode g r : ℤ) + k * colCode g r = (rowCode g t : ℤ) + k * colCode g t) :
    r = t := by
  have h (i : ℕ) (hi : i < count g) :
      -4 * (colCode g (count g) : ℤ) ≤ k * (colCode g i : ℤ) ∧
        k * (colCode g i : ℤ) ≤ 4 * (colCode g (count g) : ℤ) := by
    have hh : (colCode g i : ℤ) ≤ (colCode g (count g) : ℤ) := by
      exact_mod_cast colCode_le (g := g) hi.le
    rcases hk with rfl | rfl | rfl <;> omega
  obtain ⟨_, hh⟩ := rowCode_digits hr ht (h r hr) (h t ht) he
  have H (i : ℕ) : k * (colCode g i : ℤ) - colCode g (i + 1) =
      (digitBase g : ℤ) * (k * (i : ℤ)^2 - ((i : ℤ) + 1)^2) + (k * i - (i + 1)) := by
    simp only [colCode, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
    ring
  rw [H r, H t] at hh
  have hD : (digitBase g : ℤ) = 10 * ((count g : ℤ) + 1) := by simp [digitBase]
  have hrem := (digits_unique (Nat.cast_nonneg (digitBase g))
    (by rw [hD]; rcases hk with rfl | rfl | rfl <;> omega)
    (by rw [hD]; rcases hk with rfl | rfl | rfl <;> omega) hh).2
  rcases hk with rfl | rfl | rfl <;> omega

private theorem rowCode_inj {g : GraphData} {r t : ℕ} (hr : r < count g) (ht : t < count g)
    (he : rowCode g r = rowCode g t) : r = t := by
  apply partner_inj hr ht (k := 0) (Or.inl rfl)
  simp [he]

private theorem code_sum_eq {g : GraphData} {r c t d : ℕ}
    (hr : r < count g) (hc : c < count g) (ht : t < count g) (hd : d < count g)
    (e : colCode g c + rowCode g r = colCode g d + rowCode g t) :
    (r = t ∧ c = d) ∨ (rowLabel g r = rowLabel g t ∧ c = r + 1 ∧ d = t + 1) := by
  have h (i : ℕ) (hi : i < count g) :
      -4 * (colCode g (count g) : ℤ) ≤ (colCode g i : ℤ) ∧
        (colCode g i : ℤ) ≤ 4 * (colCode g (count g) : ℤ) := by
    have hh : (colCode g i : ℤ) ≤ (colCode g (count g) : ℤ) := by
      exact_mod_cast colCode_le (g := g) hi.le
    omega
  have he : (rowCode g r : ℤ) + colCode g c = (rowCode g t : ℤ) + colCode g d := by
    exact_mod_cast (Nat.add_comm _ _).trans (e.trans (Nat.add_comm _ _))
  obtain ⟨hl, hdg⟩ := rowCode_digits hr ht (h c hc) (h d hd) he
  rcases colCode_pair hc.le (by omega : t + 1 ≤ count g)
      hd.le (by omega : r + 1 ≤ count g) (by omega) with h | h
  · exact Or.inl ⟨by omega, h.1⟩
  · exact Or.inr ⟨hl, h.1, h.2.symm⟩

private theorem marked_allowed_succ {g : GraphData} {r : ℕ} (h : marked g r = true) :
    allowed g.2.length r (r + 1) = true := by
  obtain ⟨ho, he, _⟩ := marked_spec.1 h
  simp [allowed, Nat.ne_of_gt ho, Nat.ne_of_lt he]

private theorem allowed_of_code_sum {g : GraphData} {r c t d : ℕ}
    (hr : r < count g) (hc : c < count g) (ht : t < count g) (hd : d < count g)
    (e : colCode g c + rowCode g r = colCode g d + rowCode g t)
    (ha : allowed g.2.length t d = true) : allowed g.2.length r c = true := by
  rcases code_sum_eq hr hc ht hd e with ⟨rfl, rfl⟩ | ⟨h, rfl, rfl⟩
  · exact ha
  · by_cases hrt : r = t
    · simpa [hrt] using ha
    · exact marked_allowed_succ (same_label hrt h).1

private theorem code_diff_ne {g : GraphData} {r c t d : ℕ}
    (hr : r < count g) (hc : c < count g) (ht : t < count g) (hd : d < count g)
    (hne : r ≠ t) (ha : allowed g.2.length r c = true) :
    (colCode g c : ℤ) - rowCode g r ≠ (colCode g d : ℤ) - rowCode g t := by
  intro e
  have h (i : ℕ) (hi : i < count g) :
      -4 * (colCode g (count g) : ℤ) ≤ -(colCode g i : ℤ) ∧
        -(colCode g i : ℤ) ≤ 4 * (colCode g (count g) : ℤ) := by
    have hh : (colCode g i : ℤ) ≤ (colCode g (count g) : ℤ) := by
      exact_mod_cast colCode_le (g := g) hi.le
    omega
  obtain ⟨hl, hdg⟩ := rowCode_digits hr ht (h c hc) (h d hd) (by omega)
  rcases colCode_pair hc.le (by omega : r + 1 ≤ count g) hd.le
      (by omega : t + 1 ≤ count g) (by omega) with h | h
  · exact hne (by omega)
  · have hv := allowed_vertex ha
    rw [h.1, marked_succ_vertex (same_label hne hl).2.1] at hv
    exact same_label_distinct_vertex hne hl hv

private theorem indexPairs_mem {g : GraphData} {p : Square} :
    p ∈ indexPairs g ↔ ∃ i < count g, (colCode g i, rowCode g i) = p := by
  simp [indexPairs]

private theorem graphLayout_ok (g : GraphData) : LayoutOK (graphLayout g) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · change 0 < width g
    unfold width labelBase
    positivity
  · intro p hp
    obtain ⟨i, hi, rfl⟩ := indexPairs_mem.mp hp
    exact ⟨colCode_lt hi, rowCode_lt hi⟩
  · intro s hs
    exact List.mem_range.mp (List.mem_filter.mp hs).1
  · intro p hp q hq hne
    obtain ⟨i, hi, rfl⟩ := indexPairs_mem.mp hp
    obtain ⟨j, hj, rfl⟩ := indexPairs_mem.mp hq
    have hnot : i ≠ j := fun e => hne (by rw [e])
    change Apart (parkedSquare (width g) (colCode g i) (rowCode g i))
      (parkedSquare (width g) (colCode g j) (rowCode g j))
    unfold Apart parkedSquare highCol lowCol diagonalSum diagonalDiff
    dsimp only
    push_cast
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact fun e => hnot (rowCode_inj hi hj (by omega))
    · exact fun e => hnot ((colCode_strict g).injective (by omega))
    · intro e
      exact hnot (partner_inj hi hj (k := 4) (Or.inr (Or.inl rfl)) (by omega))
    · intro e
      exact hnot (partner_inj hi hj (k := -4) (Or.inr (Or.inr rfl)) (by omega))

private def queen (g : GraphData) (r c : ℕ) : Square :=
  freeSquare (width g) (colCode g c) (rowCode g r)

private theorem queen_col_inj {g : GraphData} {r c t d : ℕ}
    (h : (queen g r c).1 = (queen g t d).1) : c = d := by
  apply (colCode_strict g).injective
  unfold queen freeSquare lowCol at h
  dsimp only at h
  omega

private theorem queen_row_inj {g : GraphData} {r c t d : ℕ}
    (hr : r < count g) (ht : t < count g) (h : (queen g r c).2 = (queen g t d).2) : r = t := by
  apply rowCode_inj hr ht
  have hpos : 0 < width g := (graphLayout_ok g).width_pos
  unfold queen freeSquare highRow at h
  dsimp only at h
  omega

private theorem code_unblocked {g : GraphData} {r c : ℕ}
    (hr : r < count g) (hc : c < count g) :
    colCode g c + rowCode g r ∉ (graphLayout g).2.2 ↔ allowed g.2.length r c = true := by
  have hb : colCode g c + rowCode g r < 2 * width g := by
    have := rowCode_lt hr
    have := colCode_lt hc
    omega
  simp only [graphLayout, List.mem_filter, List.mem_range, hb, true_and, Bool.not_eq_true',
    List.contains_eq_mem, decide_eq_false_iff_not, not_not]
  simp only [allowedSums, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨t, ht, d, hd, hm⟩
    split at hm
    · rename_i ha
      exact allowed_of_code_sum hr hc ht hd (by simpa using hm) ha
    · simp at hm
  · intro ha
    exact ⟨r, hr, c, hc, by simp [ha]⟩

private theorem open_queen {g : GraphData} {r c : ℕ} (hr : r < count g) (hc : c < count g)
    (ha : allowed g.2.length r c = true) : Open (graphLayout g) (queen g r c) := by
  apply Open.square (p := (colCode g c, rowCode g c)) (q := (colCode g r, rowCode g r))
  · exact indexPairs_mem.mpr ⟨c, hc, rfl⟩
  · exact indexPairs_mem.mpr ⟨r, hr, rfl⟩
  · exact (code_unblocked hr hc).2 ha

private theorem unpack_open {g : GraphData} {p : Square} (hp : Open (graphLayout g) p) :
    ∃ (r c : ℕ), r < count g ∧ c < count g ∧ p = queen g r c ∧
      allowed g.2.length r c = true := by
  cases hp with
  | @square a b ha hb hf =>
    obtain ⟨c, hc, rfl⟩ := indexPairs_mem.mp ha
    obtain ⟨r, hr, rfl⟩ := indexPairs_mem.mp hb
    exact ⟨r, c, hr, hc, rfl, (code_unblocked hr hc).1 hf⟩

private structure Admissible (g : GraphData) (f : Fin (count g) → Fin (count g)) : Prop where
  inj : Function.Injective f
  allowed_edge : ∀ r : Fin (count g), allowed g.2.length r (f r) = true
  compatible : ∀ r t : Fin (count g), rowLabel g r = rowLabel g t →
    (f r : ℕ) = (r : ℕ) + 1 → (f t : ℕ) = (t : ℕ) + 1 → r = t

private theorem graph_feasible (g : GraphData) :
    NQueensCompletionFeasible (layoutBoard (graphLayout g)) ↔ ∃ f, Admissible g f := by
  classical
  rw [layout_feasible (graphLayout_ok g)]
  constructor
  · rintro ⟨S, hS⟩
    have h (r : Fin (count g)) : ∃ c : Fin (count g),
        queen g r c ∈ S ∧ allowed g.2.length r c = true := by
      obtain ⟨x, hx⟩ := hS.row (colCode g r, rowCode g r) (indexPairs_mem.mpr ⟨r, r.isLt, rfl⟩)
      obtain ⟨t, c, ht, hc, he, ha⟩ := unpack_open (hS.open_square _ hx)
      have he' := congrArg Prod.snd he
      have hrt := queen_row_inj (g := g) (c := 0) (d := c) r.isLt ht he'
      subst t
      exact ⟨⟨c, hc⟩, he ▸ hx, ha⟩
    choose f hf using h
    have hr (r : Fin (count g)) : queen g r (f r) ∈ S := (hf r).1
    refine ⟨f, ⟨?_, fun r => (hf r).2, ?_⟩⟩
    · intro r t e
      apply Fin.ext
      have hq := (not_attacks_iff _ _).1 (hS.safe _ (hr r) _ (hr t))
      have he : (queen g r (f r)).1 = (queen g t (f t)).1 := by simp [queen, freeSquare, e]
      exact queen_row_inj r.isLt t.isLt (congrArg Prod.snd
        (hq.resolve_right fun h => h.1 he))
    · intro r t hlabel hfr hft
      have hrc := (free_coordinates (colCode_lt (f r).isLt) (rowCode_lt r.isLt)).2.2.1
      have htc := (free_coordinates (colCode_lt (f t).isLt) (rowCode_lt t.isLt)).2.2.1
      have hsum : colCode g (f r) + rowCode g r = colCode g (f t) + rowCode g t := by
        have h₁ := cast_rowCode r.isLt
        have h₂ := cast_rowCode t.isLt
        rw [hlabel] at h₁
        rw [hfr, hft]
        omega
      have hs : diagonalSum (queen g r (f r)) = diagonalSum (queen g t (f t)) := by
        change diagonalSum (freeSquare _ _ _) = diagonalSum (freeSquare _ _ _)
        rw [hrc, htc, hsum]
      have e := ((not_attacks_iff _ _).1 (hS.safe _ (hr r) _ (hr t))).resolve_right
        fun h => h.2.2.1 hs
      exact Fin.ext (queen_row_inj r.isLt t.isLt (congrArg Prod.snd e))
  · rintro ⟨f, hf⟩
    let S := Finset.univ.image fun r : Fin (count g) => queen g r (f r)
    have hS (r : Fin (count g)) : queen g r (f r) ∈ S :=
      Finset.mem_image.2 ⟨r, Finset.mem_univ _, rfl⟩
    refine ⟨S, ⟨?_, ?_, ?_, ?_⟩⟩
    · intro p hp
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.1 hp
      exact open_queen r.isLt (f r).isLt (hf.allowed_edge r)
    · intro p hp q hq
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.1 hp
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.1 hq
      rw [not_attacks_iff]
      by_cases he : r = t
      · subst t
        exact Or.inl rfl
      right
      have hn : (r : ℕ) ≠ t := fun e => he (Fin.ext e)
      refine ⟨fun e => he (hf.inj (Fin.ext (queen_col_inj e))),
        fun e => hn (queen_row_inj r.isLt t.isLt e), ?_, ?_⟩
      · intro e
        have hrc := (free_coordinates (colCode_lt (f r).isLt) (rowCode_lt r.isLt)).2.2.1
        have htc := (free_coordinates (colCode_lt (f t).isLt) (rowCode_lt t.isLt)).2.2.1
        change diagonalSum (freeSquare _ _ _) = diagonalSum (freeSquare _ _ _) at e
        rw [hrc, htc] at e
        rcases code_sum_eq r.isLt (f r).isLt t.isLt (f t).isLt (by omega) with h | h
        · exact hn h.1
        · exact he (hf.compatible r t h.1 h.2.1 h.2.2)
      · intro e
        apply code_diff_ne r.isLt (f r).isLt t.isLt (f t).isLt hn (hf.allowed_edge r)
        have hw := (graphLayout_ok g).width_pos
        unfold queen freeSquare lowCol highRow diagonalDiff at e
        dsimp only at e
        omega
    · intro p hp
      obtain ⟨i, hi, rfl⟩ := indexPairs_mem.mp hp
      obtain ⟨r, hr⟩ := (Finite.injective_iff_surjective.mp hf.inj) ⟨i, hi⟩
      refine ⟨(queen g r (f r)).2, ?_⟩
      simpa only [queen, freeSquare, hr] using hS r
    · intro p hp
      obtain ⟨r, hr, rfl⟩ := indexPairs_mem.mp hp
      exact ⟨_, hS ⟨r, hr⟩⟩

open Cslib.Complexity.Karp

private def turn (lo hi t : ℕ) : ℕ :=
  if t = 0 then lo else if lo ≤ t ∧ t < hi then t + 1 else if t = hi then 0 else t

private theorem turn_lt {lo hi t bound : ℕ} (hhi : hi < bound) (hlo : lo ≤ hi) (ht : t < bound) :
    turn lo hi t < bound := by
  unfold turn
  split_ifs <;> omega

private theorem turn_injective {lo hi : ℕ} (hlo : 0 < lo) (hhi : lo ≤ hi) :
    Function.Injective (turn lo hi) := by
  intro t s h
  unfold turn at h
  split_ifs at h <;> omega

-- The center is position zero. The chosen branch runs from lo through lo + m.
private theorem turn_inside {lo m j : ℕ} (hlo : 0 < lo) (hj : j ≤ m) :
    turn lo (lo + m) (lo + j) = if j = m then 0 else lo + j + 1 := by
  unfold turn
  split_ifs <;> omega

private theorem turn_outside {lo m t : ℕ} (ht : 0 < t) (h : t < lo ∨ lo + m < t) :
    turn lo (lo + m) t = t := by
  unfold turn
  split_ifs <;> omega

private def chosenAt (m : ℕ) (color : ℕ → Fin 3) (r : ℕ) : ℕ :=
  let u := vertex m r
  let lo := (color u : ℕ) * (m + 1) + 1
  center m u + turn lo (lo + m) (offset m r)

private theorem choice_bounds (m : ℕ) (k : Fin 3) :
    0 < (k : ℕ) * (m + 1) + 1 ∧ (k : ℕ) * (m + 1) + 1 + m < stride m := by
  have h := Nat.mul_le_mul_right (m + 1) (show (k : ℕ) ≤ 2 from by have := k.isLt; omega)
  unfold stride
  omega

private theorem chosen_parts (m : ℕ) (color : ℕ → Fin 3) (r : ℕ) :
    vertex m (chosenAt m color r) = vertex m r ∧
      offset m (chosenAt m color r) =
        turn ((color (vertex m r) : ℕ) * (m + 1) + 1)
          ((color (vertex m r) : ℕ) * (m + 1) + 1 + m) (offset m r) := by
  apply mul_add_parts (stride_pos m)
  exact turn_lt (choice_bounds m _).2 (by omega) (offset_lt m r)

private theorem chosen_center (m : ℕ) (color : ℕ → Fin 3) (u : ℕ) :
    chosenAt m color (center m u) = slot m u (color u) 0 := by
  simp [chosenAt, (center_parts m u).1, (center_parts m u).2, turn, slot]

private theorem branch_intervals {m k l j : ℕ} (hne : k ≠ l) (hj : j ≤ m) :
    k * (m + 1) + j + 1 < l * (m + 1) + 1 ∨
      l * (m + 1) + 1 + m < k * (m + 1) + j + 1 := by
  rcases lt_or_gt_of_ne hne with h | h
  · have hh := Nat.mul_le_mul_right (m + 1) (show k + 1 ≤ l by omega)
    rw [Nat.add_mul, Nat.one_mul] at hh
    omega
  · have hh := Nat.mul_le_mul_right (m + 1) (show l + 1 ≤ k by omega)
    rw [Nat.add_mul, Nat.one_mul] at hh
    omega

private theorem chosen_slot {m u k j : ℕ} (color : ℕ → Fin 3) (hk : k < 3) (hj : j ≤ m) :
    chosenAt m color (slot m u k j) =
      if (color u : ℕ) = k then
        (if j = m then center m u else slot m u k (j + 1))
      else slot m u k j := by
  have hs := mul_add_parts (u := u) (stride_pos m)
    (show k * (m + 1) + j + 1 < stride m by
      have h := Nat.mul_le_mul_right (m + 1) (show k ≤ 2 by omega)
      unfold stride
      omega)
  simp only [chosenAt]
  rw [(slot_parts (u := u) hk hj).1,
    show offset m (slot m u k j) = k * (m + 1) + j + 1 from hs.2]
  by_cases h : (color u : ℕ) = k
  · rw [ite_eq_left h, h, Nat.add_right_comm (k * (m + 1)) j 1,
      turn_inside (Nat.succ_pos _) hj]
    by_cases hm : j = m
    · rw [ite_eq_left hm, ite_eq_left hm, Nat.add_zero]
    · rw [ite_eq_right hm, ite_eq_right hm, slot_succ, ← Nat.add_assoc,
        Nat.add_right_comm (k * (m + 1)) 1 j]
      rfl
  · rw [ite_eq_right h, turn_outside (Nat.succ_pos _) (branch_intervals (Ne.symm h) hj)]
    rfl

private theorem chosen_allowed (m : ℕ) (color : ℕ → Fin 3) (r : ℕ) :
    allowed m r (chosenAt m color r) = true := by
  by_cases hz : offset m r = 0
  · have hr : r = center m (vertex m r) := by have := vertex_offset m r; omega
    rw [hr, chosen_center]
    exact (allowed_center _ _ _).2 ⟨_, (color _).isLt, rfl⟩
  · have hr := slot_eq hz
    rw [← hr, chosen_slot color (branch_lt m r) (edgeIndex_le m r)]
    apply (allowed_slot (branch_lt m r) (edgeIndex_le m r)).2
    split_ifs <;> simp

private theorem chosen_injective (m : ℕ) (color : ℕ → Fin 3) :
    Function.Injective (chosenAt m color) := by
  intro r t he
  have hr := chosen_parts m color r
  have ht := chosen_parts m color t
  rw [he, ht.1] at hr
  have ho := hr.2
  rw [ht.2, hr.1] at ho
  have h := turn_injective (choice_bounds m (color (vertex m r))).1 (Nat.le_add_right _ _) ho
  rw [← vertex_offset m r, ← vertex_offset m t, hr.1, ← h]

private theorem chosen_marked {g : GraphData} {r : ℕ} {color : ℕ → Fin 3}
    (hm : marked g r = true) (hc : chosenAt g.2.length color r = r + 1) :
    (color (vertex g.2.length r) : ℕ) = branch g.2.length r := by
  obtain ⟨ho, hi, _⟩ := marked_spec.1 hm
  by_contra hn
  have h := chosen_slot (m := g.2.length) (u := vertex g.2.length r)
    color (branch_lt g.2.length r) (edgeIndex_le g.2.length r)
  rw [ite_eq_right hn, slot_eq (Nat.ne_of_gt ho), hc] at h
  omega

private theorem admissible_of_coloring {g : GraphData} (color : ℕ → Fin 3)
    (hc : ColProper color g.2) : ∃ f, Admissible g f := by
  let f (r : Fin (count g)) : Fin (count g) :=
    ⟨chosenAt g.2.length color r, by
      apply (Nat.div_lt_iff_lt_mul (stride_pos _)).1
      change vertex g.2.length (chosenAt g.2.length color r) < g.1.length
      rw [(chosen_parts _ _ _).1]
      exact vertex_lt r.isLt⟩
  refine ⟨f, ⟨fun _ _ h => Fin.ext (chosen_injective _ _ (congrArg Fin.val h)),
    fun r => chosen_allowed _ _ _, ?_⟩⟩
  intro r t hlabel hr ht
  by_contra hn
  have hne : (r : ℕ) ≠ t := fun e => hn (Fin.ext e)
  obtain ⟨hm, hmt, he, hb⟩ := same_label hne hlabel
  have hv := same_label_distinct_vertex hne hlabel
  have hcr := chosen_marked hm hr
  have hct := chosen_marked hmt ht
  obtain ⟨_, hi, hv₁⟩ := marked_spec.1 hm
  obtain ⟨_, _, hv₂⟩ := marked_spec.1 hmt
  rw [← he] at hv₂
  let e := g.2.getD (edgeIndex g.2.length r) (0, 0)
  have hem : e ∈ g.2 := by
    dsimp only [e]
    rw [List.getD_eq_getElem _ _ hi]
    exact List.getElem_mem _
  have hcol : color (vertex g.2.length r) = color (vertex g.2.length t) :=
    Fin.ext (hcr.trans (hb.trans hct.symm))
  rcases hv₁ with hh | hh <;> rcases hv₂ with hh' | hh'
  · exact hv (hh.trans hh'.symm)
  · exact hc _ hem (hh ▸ hh' ▸ hcol)
  · exact hc _ hem (hh' ▸ hh ▸ hcol.symm)
  · exact hv (hh.trans hh'.symm)

private theorem coloring_of_admissible {g : GraphData}
    (hg : ∀ e ∈ g.2, e.1 < g.1.length ∧ e.2 < g.1.length ∧ e.1 ≠ e.2)
    {f : Fin (count g) → Fin (count g)} (hf : Admissible g f) :
    ∃ color, ColProper color g.2 := by
  classical
  let m := g.2.length
  let mid (u : Fin g.1.length) : Fin (count g) := ⟨center m u, center_lt u.isLt⟩
  have h (u : Fin g.1.length) : ∃ k : Fin 3, (f (mid u) : ℕ) = slot m u k 0 := by
    obtain ⟨k, hk, he⟩ := (allowed_center m u _).1 (hf.allowed_edge (mid u))
    exact ⟨⟨k, hk⟩, he⟩
  choose k hk using h
  let color (u : ℕ) : Fin 3 := if hu : u < g.1.length then k ⟨u, hu⟩ else 0
  have hcolor (u : Fin g.1.length) : color u = k u := by simp [color, u.isLt]
  have forward (u : Fin g.1.length) (j : ℕ) (hj : j ≤ m) :
      (f ⟨slot m u (k u) j, slot_lt u.isLt (k u).isLt hj⟩ : ℕ) =
        if j = m then center m u else slot m u (k u) (j + 1) := by
    induction j with
    | zero =>
      let r : Fin (count g) := ⟨slot m u (k u) 0, slot_lt u.isLt (k u).isLt hj⟩
      rcases (allowed_slot (k u).isLt hj).1 (hf.allowed_edge r) with h | h
      · have he := hf.inj (Fin.ext (h.trans (hk u).symm))
        have hoff := congrArg (fun a : Fin (count g) => offset m a) he
        exact ((slot_parts (u := (u : ℕ)) (k u).isLt hj).2.1
          (hoff.trans (center_parts m u).2)).elim
      · exact h
    | succ j ih =>
      let r : Fin (count g) := ⟨slot m u (k u) (j+1), slot_lt u.isLt (k u).isLt hj⟩
      rcases (allowed_slot (k u).isLt hj).1 (hf.allowed_edge r) with h | h
      · have hj' : j ≤ m := by omega
        have ha := ih hj'
        rw [ite_eq_right (by omega : j ≠ m)] at ha
        have he := congrArg Fin.val (hf.inj (Fin.ext (h.trans ha.symm)))
        change slot m u (k u) (j + 1) = slot m u (k u) j at he
        rw [slot_succ] at he
        omega
      · exact h
  refine ⟨color, fun e hem heq => ?_⟩
  obtain ⟨hu, hv, hne⟩ := hg e hem
  let u : Fin g.1.length := ⟨e.1, hu⟩
  let v : Fin g.1.length := ⟨e.2, hv⟩
  have hvk : k u = k v := (hcolor u).symm.trans (heq.trans (hcolor v))
  obtain ⟨j, hj, he⟩ := List.getElem_of_mem hem
  have hget : g.2.getD j (0, 0) = e := (List.getD_eq_getElem _ _ hj).trans he
  let r : Fin (count g) := ⟨slot m u (k u) j, slot_lt hu (k u).isLt hj.le⟩
  let t : Fin (count g) := ⟨slot m v (k v) j, slot_lt hv (k v).isLt hj.le⟩
  obtain ⟨hrv, hro, hrk, hrj⟩ := slot_parts (u := (u : ℕ)) (k u).isLt hj.le
  obtain ⟨htv, hto, htk, htj⟩ := slot_parts (u := (v : ℕ)) (k v).isLt hj.le
  have hm : marked g r = true := marked_spec.2
    ⟨Nat.pos_of_ne_zero hro, hrj.symm ▸ hj, Or.inl (hrv.trans (by rw [hrj, hget]))⟩
  have hm' : marked g t = true := marked_spec.2
    ⟨Nat.pos_of_ne_zero hto, htj.symm ▸ hj, Or.inr (htv.trans (by rw [htj, hget]))⟩
  have hl : rowLabel g r = rowLabel g t := by
    simp only [rowLabel, hm, hm', ite_true]
    dsimp only [r, t]
    rw [hrj, htj, hrk, htk, hvk]
  have hne' : j ≠ m := Nat.ne_of_lt hj
  have hfr : (f r : ℕ) = r + 1 := by
    simpa only [ite_eq_right hne', slot_succ] using forward u j hj.le
  have hft : (f t : ℕ) = t + 1 := by
    simpa only [ite_eq_right hne', slot_succ] using forward v j hj.le
  have hrt := congrArg (fun a : Fin (count g) => vertex m a) (hf.compatible r t hl hfr hft)
  exact hne (hrv.symm.trans (hrt.trans htv))

private theorem graphBoard_correct (g : GraphData)
    (hg : ∀ e ∈ g.2, e.1 < g.1.length ∧ e.2 < g.1.length ∧ e.1 ≠ e.2) :
    nQueensCompletionDec (bitEncode (layoutBoard (graphLayout g))) = true ↔
      (edgeGraph g.1.length g.2).Colorable 3 := by
  classical
  rw [nQueensCompletionDec, bitDecode_bitEncode, decide_eq_true_eq]
  simp only [layout_wellFormed (graphLayout_ok g), true_and, graph_feasible,
    colorable_iff_exists_colProper hg]
  exact ⟨fun ⟨_, h⟩ => coloring_of_admissible hg h, fun ⟨c, h⟩ => admissible_of_coloring c h⟩

open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyEncode)

private theorem rawGetD {α : Type} [BitstringEncoding α] (d : α) :
    PolyRaw (fun p : List α × ℕ => p.1.getD p.2 d) := by
  obtain ⟨F, hF, h⟩ := PolyRaw.dropTakeOne (β := α)
  refine ⟨fun s => if (F s).isEmpty then bitEncode d else firstFrame (F s),
    polyIte (hF.comp polyIsEmpty) (polyConst _) (hF.comp polyFirstFrame), ?_⟩
  rintro ⟨l, k⟩
  simp only at h ⊢
  rw [h]
  by_cases hk : k < l.length
  · have ht : (l.drop k).take 1 = [l[k]] := List.take_one_drop_eq_of_lt_length hk
    have hne : (bitEncode [l[k]]).isEmpty ≠ true := by
      intro he
      have hlen := PolyRaw.length_le_encode_list [l[k]]
      rw [List.isEmpty_iff.mp he] at hlen
      simp at hlen
    rw [ht, ite_eq_right hne, PolyRaw.encode_cons, firstFrame_delimit,
      List.getD_eq_getElem _ _ hk]
  · have hd : l.drop k = [] := List.drop_eq_nil_of_le (by omega)
    rw [hd, List.take_nil, PolyRaw.encode_nil]
    rw [List.getD_eq_default _ _ (Nat.le_of_not_gt hk)]
    rfl

private theorem rawAny {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {L : α → List β} {P : α × β → Bool} (hl : PolyRaw L) (hp : PolyRaw P) :
    PolyRaw (fun a => (L a).any fun b => P (a, b)) := by
  obtain ⟨F, hF, h⟩ := PolyRaw.listMap (f := fun a b => P (a, b)) hl hp
  refine ⟨fun s => [anyF (fun _ ys => ys.headD false) [] (F s)], ?_, fun a => ?_⟩
  · exact polyBit (polyAnyF (P := fun _ ys => ys.headD false)
      (polyHead polyAfterFrame) (polyConst []) hF)
  · change [anyF (fun _ ys => ys.headD false) [] (F (bitEncode a))] =
      [(L a).any fun b => P (a, b)]
    rw [h a, anyF_decode (Q := @id Bool) (bitDecode_bitEncode _)]
    · rw [List.any_map]
      rfl
    · intro b v hb
      rw [bool_eq_of_decode hb]
      rfl

private theorem rawNot {α : Type} [BitstringEncoding α] {f : α → Bool} (hf : PolyRaw f) :
    PolyRaw (fun a => !(f a)) :=
  (PolyRaw.ite hf (PolyRaw.const false) (PolyRaw.const true)).congr fun a => by
    cases f a <;> rfl

private theorem rawFilter {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {L : α → List β} {P : α × β → Bool} (hl : PolyRaw L) (hp : PolyRaw P) :
    PolyRaw (fun a => (L a).filter fun b => P (a, b)) := by
  apply (PolyRaw.listFlatMap (f := fun a b => if P (a, b) then [b] else []) hl
    (PolyRaw.ite hp (PolyRaw.singleton PolyRaw.snd) PolyRaw.nil)).congr
  intro a
  induction L a with
  | nil => rfl
  | cons b l ih => by_cases h : P (a, b) = true <;> simp [h, ih]

private theorem rawEq {α : Type} [BitstringEncoding α] {f g : α → ℕ}
    (hf : PolyRaw f) (hg : PolyRaw g) : PolyRaw (fun a => f a == g a) :=
  ((hf.pair hg).comp PolyRaw.natEq).congr fun a => by
    rw [Bool.eq_iff_iff, decide_eq_true_eq, beq_iff_eq]

private theorem rawSquareEq {α : Type} [BitstringEncoding α] {f g : α → Square}
    (hf : PolyRaw f) (hg : PolyRaw g) : PolyRaw (fun a => f a == g a) :=
  PolyRaw.boolOp (· && ·) (rawEq (hf.comp PolyRaw.fst) (hg.comp PolyRaw.fst))
    (rawEq (hf.comp PolyRaw.snd) (hg.comp PolyRaw.snd))

private theorem rawScale {α : Type} [BitstringEncoding α] (n : ℕ) {f : α → ℕ}
    (hf : PolyRaw f) : PolyRaw (fun a => n * f a) := (PolyRaw.const n).natMul hf

private theorem rawShift {α : Type} [BitstringEncoding α] (n : ℕ) {f : α → ℕ}
    (hf : PolyRaw f) : PolyRaw (fun a => f a + n) := hf.natAdd (PolyRaw.const n)

private theorem rawStride : PolyRaw stride := rawShift 1 (rawScale 3 (rawShift 1 PolyRaw.id))

private theorem rawIndexParts {α : Type} [BitstringEncoding α] {m i : α → ℕ}
    (hm : PolyRaw m) (hi : PolyRaw i) :
    PolyRaw (fun a => vertex (m a) (i a)) ∧
      PolyRaw (fun a => offset (m a) (i a)) ∧
      PolyRaw (fun a => edgeIndex (m a) (i a)) ∧
      PolyRaw (fun a => branch (m a) (i a)) := by
  have h := hm.comp rawStride
  have ho := (hi.pair h).comp BinaryNatArith.natMod_raw
  have hs := ho.natSub (PolyRaw.const 1)
  have hd := rawShift 1 hm
  exact ⟨hi.natDiv h, ho, (hs.pair hd).comp BinaryNatArith.natMod_raw, hs.natDiv hd⟩

private theorem rawAllowed : PolyRaw (fun p : ℕ × ℕ × ℕ => allowed p.1 p.2.1 p.2.2) := by
  let T := ℕ × ℕ × ℕ
  have hm : PolyRaw (fun p : T => p.1) := PolyRaw.fst
  have hr : PolyRaw (fun p : T => p.2.1) := PolyRaw.snd_fst
  have hc : PolyRaw (fun p : T => p.2.2) := PolyRaw.snd_snd
  obtain ⟨hv, ho, he, _⟩ := rawIndexParts hm hr
  have hC : PolyRaw (fun p : T => center p.1 (vertex p.1 p.2.1)) :=
    hv.natMul (hm.comp rawStride)
  have h₁ : PolyRaw (fun p : T => (List.range 3).any fun k => p.2.2 == slot p.1
      (vertex p.1 p.2.1) k 0) := by
    apply rawAny (P := fun a : T × ℕ => a.1.2.2 == slot a.1.1
      (vertex a.1.1 a.1.2.1) a.2 0) (PolyRaw.const (List.range 3))
    apply rawEq (PolyRaw.fst.comp hc)
    exact (PolyRaw.fst.comp hC).natAdd (rawShift 1
      (PolyRaw.snd.natMul (rawShift 1 (PolyRaw.fst.comp hm))))
  apply (PolyRaw.ite ((ho.pair (PolyRaw.const 0)).comp PolyRaw.natEq) h₁
    (PolyRaw.boolOp (· || ·) (rawEq hc hr)
      (rawEq hc (PolyRaw.ite ((he.pair hm).comp PolyRaw.natEq) hC (rawShift 1 hr))))).congr
  intro p
  simp only [decide_eq_true_eq, allowed]

private theorem rawCount : PolyRaw count :=
  (PolyRaw.fst.comp PolyRaw.length).natMul ((PolyRaw.snd.comp PolyRaw.length).comp rawStride)

private theorem rawColCode : PolyRaw (fun p : GraphData × ℕ => colCode p.1 p.2) :=
  (((rawScale 10 (rawShift 1 (PolyRaw.fst.comp rawCount))).natMul PolyRaw.snd).natMul
    PolyRaw.snd).natAdd PolyRaw.snd

private theorem rawLabelBase : PolyRaw labelBase :=
  rawScale 10 (rawShift 1 ((PolyRaw.id.pair rawCount).comp rawColCode))

private theorem rawRowCode : PolyRaw (fun p : GraphData × ℕ => rowCode p.1 p.2) := by
  let T := GraphData × ℕ
  have hm : PolyRaw (fun p : T => p.1.2.length) :=
    PolyRaw.fst.comp (PolyRaw.snd.comp PolyRaw.length)
  obtain ⟨hv, ho, he, hb⟩ := rawIndexParts hm (PolyRaw.snd (α := GraphData) (β := ℕ))
  have hE := ((PolyRaw.fst.comp PolyRaw.snd).pair he).comp (rawGetD (0, 0))
  have ht := PolyRaw.boolOp (· && ·)
    (PolyRaw.boolOp (· && ·) (((PolyRaw.const 0).pair ho).comp PolyRaw.natLt)
      ((he.pair hm).comp PolyRaw.natLt))
    (PolyRaw.boolOp (· || ·) (rawEq hv (hE.comp PolyRaw.fst)) (rawEq hv (hE.comp PolyRaw.snd)))
  have hl := PolyRaw.ite ht (rawShift 1 ((rawScale 3 he).natAdd hb))
    (rawShift 1 ((rawScale 3 hm).natAdd PolyRaw.snd))
  exact ((PolyRaw.fst.comp rawLabelBase).natMul hl).natSub
    ((PolyRaw.fst.pair (rawShift 1 PolyRaw.snd)).comp rawColCode)

private theorem rawWidth : PolyRaw width := rawLabelBase.natMul
  (rawShift 1 ((rawScale 3 (PolyRaw.snd.comp PolyRaw.length)).natAdd rawCount))

private noncomputable def countBudget : Polynomial ℕ := 4 * (Polynomial.X + 1)^2

private noncomputable def widthBudget : Polynomial ℕ :=
  120 * (countBudget + 1)^3 * (3 * Polynomial.X + countBudget + 1)

private theorem graph_budget (g : GraphData) :
    count g ≤ countBudget.eval (bitEncode g).length ∧
      width g ≤ widthBudget.eval (bitEncode g).length := by
  have h₁ : g.1.length ≤ (bitEncode g).length := by
    rw [PolyRaw.encode_prod, List.length_append, length_delimit]
    have := PolyRaw.length_le_encode_list g.1
    omega
  have h₂ : g.2.length ≤ (bitEncode g).length := by
    rw [PolyRaw.encode_prod, List.length_append]
    have := PolyRaw.length_le_encode_list g.2
    omega
  have hcount : count g ≤ countBudget.eval (bitEncode g).length := by
    simp only [countBudget, count, stride, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_add, Polynomial.eval_ofNat, Polynomial.eval_one, Polynomial.eval_X]
    calc
      g.1.length * (3 * (g.2.length + 1) + 1) ≤
          (bitEncode g).length * (3 * ((bitEncode g).length + 1) + 1) := by gcongr
      _ ≤ 4 * ((bitEncode g).length + 1)^2 := by nlinarith
  refine ⟨hcount, ?_⟩
  have hcol : colCode g (count g) ≤ 11 * (count g + 1)^3 := by
    unfold colCode digitBase
    nlinarith only [Nat.zero_le (count g), Nat.zero_le ((count g)^2), Nat.zero_le ((count g)^3)]
  have hbase : labelBase g ≤ 120 * (count g + 1)^3 := by
    unfold labelBase
    have h : 0 < (count g + 1)^3 := pow_pos (Nat.succ_pos _) _
    omega
  simp only [widthBudget, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_ofNat, Polynomial.eval_one, Polynomial.eval_X]
  unfold width
  calc
    _ ≤ (120 * (count g + 1)^3) * (3 * g.2.length + count g + 1) := Nat.mul_le_mul_right _ hbase
    _ ≤ _ := by gcongr

private theorem rawIndices : PolyRaw (fun g : GraphData => List.range (count g)) :=
  PolyRaw.range rawCount countBudget fun g => (graph_budget g).1

private theorem rawAllowedSums : PolyRaw allowedSums := by
  apply PolyRaw.listFlatMap rawIndices
  apply PolyRaw.listFlatMap (PolyRaw.fst.comp rawIndices)
  let T := (GraphData × ℕ) × ℕ
  have hg : PolyRaw (fun p : T => p.1.1) := PolyRaw.fst.comp PolyRaw.fst
  have hr : PolyRaw (fun p : T => p.1.2) := PolyRaw.fst.comp PolyRaw.snd
  have hc : PolyRaw (fun p : T => p.2) := PolyRaw.snd
  have h := ((hg.comp (PolyRaw.snd.comp PolyRaw.length)).pair (hr.pair hc)).comp rawAllowed
  exact PolyRaw.ite h (PolyRaw.singleton
    (((hg.pair hc).comp rawColCode).natAdd ((hg.pair hr).comp rawRowCode))) PolyRaw.nil

private theorem rawGraphLayout : PolyRaw graphLayout := by
  have hR := PolyRaw.range (rawScale 2 rawWidth) (2 * widthBudget) fun g => by
    simpa using Nat.mul_le_mul_left 2 (graph_budget g).2
  have hs : PolyRaw (fun p : GraphData × ℕ => (allowedSums p.1).contains p.2) :=
    (rawAny (PolyRaw.fst.comp rawAllowedSums) (rawEq
      (PolyRaw.fst.comp PolyRaw.snd) PolyRaw.snd)).congr fun p => by
        rw [Bool.eq_iff_iff]
        simp only [List.any_eq_true, beq_iff_eq, List.contains_eq_mem, decide_eq_true_eq]
        simp
  exact rawWidth.pair ((PolyRaw.listMap rawIndices (rawColCode.pair rawRowCode)).pair
    (rawFilter hR (rawNot hs)))

private theorem rawUsedBit : PolyRaw (fun p : Layout × ℕ => usedBit p.1 p.2) := by
  let T := Layout × ℕ
  have hw : PolyRaw (fun p : T => p.1.1) := PolyRaw.fst.comp PolyRaw.fst
  have hx : PolyRaw (fun p : T => p.2) := PolyRaw.snd
  have hp : PolyRaw (fun p : T => p.1.2.1) := PolyRaw.fst.comp PolyRaw.snd_fst
  have hs : PolyRaw (fun p : T => p.1.2.2) := PolyRaw.fst.comp PolyRaw.snd_snd
  exact PolyRaw.boolOp (· || ·)
    (rawAny hp (PolyRaw.boolOp (· || ·)
      (rawEq (PolyRaw.fst.comp hx) (rawShift 2 (rawScale 6 (PolyRaw.snd.comp PolyRaw.fst))))
      (rawEq (PolyRaw.fst.comp hx)
        ((rawScale 540 (PolyRaw.fst.comp hw)).natAdd
          (rawScale 3 (PolyRaw.snd.comp PolyRaw.snd))))))
    (rawAny hs (PolyRaw.boolOp (· || ·)
      (rawEq (PolyRaw.fst.comp hx)
        (rawShift 2 ((rawScale 60 (PolyRaw.fst.comp hw)).natAdd (rawScale 12 PolyRaw.snd))))
      (rawEq (PolyRaw.fst.comp hx)
        ((rawScale 510 (PolyRaw.fst.comp hw)).natSub (rawScale 3 PolyRaw.snd)))))

private theorem rawFixedBit : PolyRaw (fun p : Layout × Square => fixedBit p.1 p.2) := by
  let T := Layout × Square
  have hw : PolyRaw (fun p : T => p.1.1) := PolyRaw.fst.comp PolyRaw.fst
  have hx : PolyRaw (fun p : T => p.2.1) := PolyRaw.snd_fst
  have hy : PolyRaw (fun p : T => p.2.2) := PolyRaw.snd_snd
  have hs : PolyRaw (fun p : T => boardSide p.1.1) := rawShift 1 (rawScale 600 hw)
  have hp : PolyRaw (fun p : T => p.1.2.1) := PolyRaw.fst.comp PolyRaw.snd_fst
  have hb : PolyRaw (fun p : T => p.1.2.2) := PolyRaw.fst.comp PolyRaw.snd_snd
  have hX := rawScale 2 hx
  have hBase : PolyRaw (fun p : T => baseline p.1.1 p.2.1) :=
    (PolyRaw.ite ((hX.pair hs).comp PolyRaw.natLt) hX (hX.natSub hs)).congr fun p => by
      simp only [decide_eq_true_eq, baseline]
  have hUsed := (PolyRaw.fst.pair hx).comp rawUsedBit
  have hPark := ((rawScale 540 (PolyRaw.fst.comp hw)).natAdd
    (rawScale 3 (PolyRaw.snd.comp PolyRaw.snd))).pair
    (rawScale 2 (rawShift 2 (rawScale 6 (PolyRaw.snd.comp PolyRaw.fst))))
  have hLow := rawShift 2 ((rawScale 60 (PolyRaw.fst.comp hw)).natAdd (rawScale 12 PolyRaw.snd))
  have hHigh := (rawScale 510 (PolyRaw.fst.comp hw)).natSub (rawScale 3 PolyRaw.snd)
  have hRow := (rawScale 420 (PolyRaw.fst.comp hw)).natSub (rawShift 1 (rawScale 6 PolyRaw.snd))
  exact PolyRaw.boolOp (· || ·)
    (PolyRaw.boolOp (· || ·) (PolyRaw.boolOp (· && ·) (rawNot hUsed) (rawEq hy hBase))
      (rawAny hp (rawSquareEq (PolyRaw.fst.comp PolyRaw.snd) hPark)))
    (rawAny hb (PolyRaw.boolOp (· || ·)
      (rawSquareEq (PolyRaw.fst.comp PolyRaw.snd) (hLow.pair hRow))
      (rawSquareEq (PolyRaw.fst.comp PolyRaw.snd) (hHigh.pair (rawScale 2 hLow)))))

private theorem rawBoard : PolyRaw (fun g : GraphData => layoutBoard (graphLayout g)) := by
  have hR := PolyRaw.range (rawShift 1 (rawScale 600 rawWidth)) (600 * widthBudget + 1) fun g => by
    simpa using Nat.add_le_add_right (Nat.mul_le_mul_left 600 (graph_budget g).2) 1
  apply PolyRaw.listMap (f := fun g y => (List.range (boardSide (width g))).map fun x =>
    fixedBit (graphLayout g) (x, y)) hR
  apply PolyRaw.listMap (f := fun p x => fixedBit (graphLayout p.1) (x, p.2))
    (PolyRaw.fst.comp hR)
  exact ((PolyRaw.fst.comp (PolyRaw.fst.comp rawGraphLayout)).pair
    (PolyRaw.snd.pair (PolyRaw.fst.comp PolyRaw.snd))).comp rawFixedBit

-- The scanner frames the count and each edge pair while reading the unary graph code.
private def markBits (x : List Bool) : List Bool := x.flatMap fun b => [true, b]

private theorem markBits_close (x : List Bool) : markBits x ++ [false] = delimit x := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    change true :: b :: (markBits x ++ [false]) = true :: b :: delimit x
    rw [ih]

private def graphStep (part : Fin 3) (b : Bool) : Fin 3 × List Bool :=
  if b then
    let bits := markBits (bitEncode ([true] : List Bool))
    (part, if part = 1 then markBits bits else bits)
  else if part = 1 then (2, markBits [false]) else (1, [false])

private abbrev scanGraph (part : Fin 3) := scan graphStep (fun _ => []) part

private theorem scanGraph_run (part : Fin 3) (n : ℕ) (xs : List Bool) :
    scanGraph part (List.replicate n true ++ false :: xs) =
      (if part = 1 then markBits (delimit (bitEncode (List.replicate n true)))
       else delimit (bitEncode (List.replicate n true))) ++
      scanGraph (if part = 1 then 2 else 1) xs := by
  induction n with
  | zero =>
    by_cases h : part = 1 <;> simp [h, scanGraph, scan, graphStep] <;> rfl
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append]
    change (graphStep part true).2 ++ scanGraph part (List.replicate n true ++ false :: xs) = _
    rw [ih]
    by_cases h : part = 1 <;>
      simp [graphStep, h, PolyRaw.encode_cons, PolyRaw.encode_nil, PolyRaw.encode_bool,
        delimit, markBits]

private abbrev UnaryEdges := List (List Bool × List Bool)

private def unaryEdges (es : List Square) : UnaryEdges :=
  es.map fun p => (List.replicate p.1 true, List.replicate p.2 true)

private theorem scanGraph_edges (es : List Square) :
    scanGraph 1 (edgeBits es) = bitEncode (unaryEdges es) := by
  induction es with
  | nil => rfl
  | cons p es ih =>
    simp only [edgeBits, List.flatMap_cons, List.append_assoc, List.cons_append]
    change scanGraph 1 (List.replicate p.1 true ++ false ::
      (List.replicate p.2 true ++ false :: edgeBits es)) = _
    rw [scanGraph_run, scanGraph_run]
    change markBits (delimit (bitEncode (List.replicate p.1 true))) ++
      (delimit (bitEncode (List.replicate p.2 true)) ++ scanGraph 1 (edgeBits es)) = _
    rw [ih]
    simp only [unaryEdges, List.map_cons, PolyRaw.encode_cons, PolyRaw.encode_pair,
      ← markBits_close]
    simp [markBits, List.flatMap_append, List.append_assoc]

private def readLengths (p : List Bool × UnaryEdges) : GraphData :=
  (p.1, p.2.map fun e => (e.1.length, e.2.length))

private def readColor (x : List Bool) : GraphData :=
  (bitDecode (α := List Bool × UnaryEdges) (scanGraph 0 x)).elim ([], []) readLengths

private theorem readColor_encode (n : ℕ) (es : List Square) :
    readColor (encodeE n es) = (List.replicate n true, es) := by
  unfold readColor
  rw [encodeE_eq, scanGraph_run]
  change (bitDecode (α := List Bool × UnaryEdges)
    (delimit (bitEncode (List.replicate n true)) ++ scanGraph 1 (edgeBits es))).elim _ _ = _
  rw [scanGraph_edges, ← PolyRaw.encode_pair, bitDecode_bitEncode]
  simp [readLengths, unaryEdges, List.map_map, Function.comp_def]

private theorem polyReadColor : IsPolyTime readColor := by
  have hL : PolyRaw readLengths := PolyRaw.fst.pair
    (PolyRaw.listMap PolyRaw.snd
      ((PolyRaw.snd_fst.comp PolyRaw.length).pair (PolyRaw.snd_snd.comp PolyRaw.length)))
  have hc := polyCanonical_list polyCanonical_bool
  have hd := polyDecodable_list polyDecodable_bool
  exact (polyScan graphStep (fun _ => []) 0).comp
    (PolyRaw.decodeElim (polyCanonical_prod hc (polyCanonical_list (polyCanonical_prod hc hc)))
      (polyDecodable_prod hd (polyDecodable_list (polyDecodable_prod hd hd))) hL ([], []))

private def reduceQueens : List Bool → List Bool :=
  (fun g => bitEncode (layoutBoard (graphLayout g))) ∘ readColor ∘ reduceCol

private theorem reduceQueens_correct (x : List Bool) :
    Cslib.CookLevin.satDec x = nQueensCompletionDec (reduceQueens x) := by
  rw [satDec_eq_col3Dec_reduceCol]
  simp only [reduceQueens, Function.comp_apply]
  have he (n : ℕ) (es : List Square)
      (hg : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
      col3Dec (encodeE n es) =
        nQueensCompletionDec
          (bitEncode (layoutBoard (graphLayout (readColor (encodeE n es))))) := by
    rw [readColor_encode, Bool.eq_iff_iff, col3Dec_encodeE_eq_true, graphBoard_correct]
    · rw [List.length_replicate]
      exact and_iff_right (fun e hm => ⟨(hg e hm).1, (hg e hm).2.1⟩)
    · simpa using hg
  cases hx : Cslib.CookLevin.decodeCNF x with
  | none =>
    simp only [reduceCol, hx, noCol]
    apply he
    decide
  | some φ =>
    simp only [reduceCol, hx, toCol]
    exact he _ _ fun e hm => (colGood_colSt φ).em_lt e (List.mem_reverse.mp hm)

/-- **SAT reduces to N-QUEENS COMPLETION.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Gent, Jefferson and Nightingale (2017), Theorem 37. -/
public theorem satDec_polyManyOneRed_nQueensCompletion :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec nQueensCompletionDec
    := by
  have h : IsPolyTime (fun g : GraphData => layoutBoard (graphLayout g)) := rawBoard.isPolyTime
  have hf : IsPolyTime (fun g : GraphData => bitEncode (layoutBoard (graphLayout g))) :=
    h.comp polyEncode
  refine ⟨reduceQueens, ?_, reduceQueens_correct⟩
  unfold reduceQueens
  exact (isPolyTime_reduceCol.comp polyReadColor).comp hf

end MetaMathlibExt.Complexity.NPComplete.NQueensCompletion

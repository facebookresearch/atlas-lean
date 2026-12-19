/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Int.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Linarith

/-! # No draws on a filled Hex board

The two axes follow rows of hexagons. Each unit coordinate square has the additional hex-cell
adjacency from its lower right corner to its upper left corner. Outside coordinates are ignored.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Theorem 1.2.6, p. 23, concerns a filled standard Hex
board with a nonempty interior and four colored boundary segments. The row coordinates and
extra diagonal adjacency are the encoding used here.
-/

@[expose] public section

namespace MathlibExt.GameTheory.Hex

abbrev Cell := ℕ × ℕ

/-- **Hex neighbours.** The six possible neighbours of a cell differ by one row step, one column
step, or a row step and an opposite column step. The two coordinates index hexagons, not corners.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, §1.2.1, p. 22, describes the Hex board and chains of
adjacent hexagons. The six neighbor offsets in natural row coordinates are defined here. -/
def Adjacent (p q : Cell) : Prop :=
  (p.1 = q.1 ∧ (p.2 + 1 = q.2 ∨ q.2 + 1 = p.2)) ∨
  (p.2 = q.2 ∧ (p.1 + 1 = q.1 ∨ q.1 + 1 = p.1)) ∨
  (p.1 + 1 = q.1 ∧ q.2 + 1 = p.2) ∨ (q.1 + 1 = p.1 ∧ p.2 + 1 = q.2)

private theorem adj_symm {p q : Cell} (h : Adjacent p q) : Adjacent q p := by
  unfold Adjacent at *; omega

-- Blue starts at the left and yellow at the bottom. A chain of length zero is allowed.
inductive Chain (n : ℕ) (color : Cell → Bool) (blue : Bool) : Cell → Prop where
  | start (p : Cell) (hx : p.1 ≤ n) (hy : p.2 ≤ n) (hc : color p = blue)
      (edge : if blue then p.1 = 0 else p.2 = 0) : Chain n color blue p
  | step {p : Cell} (path : Chain n color blue p) (q : Cell) (hx : q.1 ≤ n) (hy : q.2 ≤ n)
      (hc : color q = blue) (adj : Adjacent p q) : Chain n color blue q

def Crossing (n : ℕ) (color : Cell → Bool) (blue : Bool) : Prop :=
  ∃ p, Chain n color blue p ∧ (if blue then p.1 = n else p.2 = n)

-- The four labels distinguish the components attached to the two starting sides from the rest.
open Classical in
private noncomputable def label (n : ℕ) (color : Cell → Bool) (p : Cell) : Fin 4 :=
  if color p then (if Chain n color true p then 0 else 2)
  else (if Chain n color false p then 1 else 3)

private abbrev Allowed (a b : Fin 4) : Prop :=
  ¬ (a = 0 ∧ b = 2 ∨ a = 2 ∧ b = 0 ∨ a = 1 ∧ b = 3 ∨ a = 3 ∧ b = 1)

private theorem neighbors {n : ℕ} {color : Cell → Bool} {p q : Cell}
    (px : p.1 ≤ n) (py : p.2 ≤ n) (qx : q.1 ≤ n) (qy : q.2 ≤ n) (had : Adjacent p q) :
    Allowed (label n color p) (label n color q) := by
  have next {b} (hp : Chain n color b p) (hq : color q = b) := hp.step q qx qy hq had
  have prev {b} (hq : Chain n color b q) (hp : color p = b) := hq.step p px py hp (adj_symm had)
  unfold Allowed label
  cases hp : color p <;> cases hq : color q <;> simp only [Bool.false_eq_true, ite_false, ite_true]
    <;> split_ifs <;> first | decide | simp_all

-- Signed flux is zero except on an edge between the two starting-side labels.
private def flux (a b : Fin 4) : ℤ := if a = 0 ∧ b = 1 then 1 else if a = 1 ∧ b = 0 then -1 else 0
private def mark (a b : Fin 4) : ℤ := if a = b then 1 else 0

private theorem triangle : ∀ a b c : Fin 4, Allowed a b → Allowed b c → Allowed a c →
    flux a b + flux b c = flux a c := by decide
private theorem bottom_flux : ∀ a b : Fin 4, Allowed a b → a ≠ 3 → b ≠ 3 →
    flux a b = mark a 0 - mark b 0 := by decide
private theorem left_flux : ∀ a b : Fin 4, Allowed a b → a ≠ 2 → b ≠ 2 →
    flux a b = mark b 1 - mark a 1 := by decide

private def line (z : ℕ → Fin 4) : ℕ → ℤ
  | 0 => 0
  | k + 1 => line z k + flux (z k) (z (k + 1))

private theorem telescopes (z : ℕ → Fin 4) (f : ℕ → ℤ) (m : ℕ)
    (h : ∀ k < m, flux (z k) (z (k + 1)) = f (k + 1) - f k) : line z m = f m - f 0 := by
  induction m with
  | zero => simp [line]
  | succ m ih => rw [line, ih (fun k hk => h k (by omega)), h m (by omega)]; omega

-- The two elementary triangles imply equal line integrals around either route around a square.
private theorem boundary (z : ℕ → ℕ → Fin 4) (n : ℕ)
    (square : ∀ x < n, ∀ y < n,
      flux (z x y) (z (x + 1) y) + flux (z (x + 1) y) (z (x + 1) (y + 1)) =
        flux (z x y) (z x (y + 1)) + flux (z x (y + 1)) (z (x + 1) (y + 1))) :
    line (fun x => z x 0) n + line (z n) n = line (z 0) n + line (fun x => z x n) n := by
  have strip (y : ℕ) (hy : y < n) (x : ℕ) (hx : x ≤ n) :
      line (fun k => z k y) x + flux (z x y) (z x (y + 1)) =
        flux (z 0 y) (z 0 (y + 1)) + line (fun k => z k (y + 1)) x := by
    induction x with
    | zero => simp [line]
    | succ x ih => simp only [line]; linarith [ih (by omega), square x (by omega) y hy]
  suffices ∀ y ≤ n, line (fun x => z x 0) n + line (z n) y =
      line (z 0) y + line (fun x => z x y) n from this n le_rfl
  intro y hy
  induction y with
  | zero => simp [line]
  | succ y ih => simp only [line]; linarith [ih (by omega), strip y (by omega) n le_rfl]

/-- **A filled Hex board has a crossing.** On the standard rhombus of $(n+1)\times(n+1)$ cells,
colour every cell blue (`true`) or yellow (`false`). There is a chain of adjacent blue cells from
the left to the
right side or a chain of adjacent yellow cells from the bottom to the top. The four sides
represent the precoloured boundary segments in cyclic order. This is an existence statement;
it neither assumes a move order nor asserts a first-player strategy.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Theorem 1.2.6, p. 23, asserts existence of a same-color
crossing for a filled standard board with nonempty interior and two boundary segments of
each color. The coordinate statement with left–right and bottom–top chains, including the
one-cell case with a zero-step chain, is proved here. -/
theorem filled_board_has_crossing (n : ℕ) (color : Cell → Bool) :
    Crossing n color true ∨ Crossing n color false := by
  classical
  by_contra! h
  let z (x y : ℕ) := label n color (x, y)
  have H x y (hx : x < n) (hy : y ≤ n) : Allowed (z x y) (z (x + 1) y) :=
    neighbors (by exact hx.le) hy (by omega) hy (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩))
  have V x y (hx : x ≤ n) (hy : y < n) : Allowed (z x y) (z x (y + 1)) :=
    neighbors hx hy.le hx (by omega) (Or.inl ⟨rfl, Or.inl rfl⟩)
  have D x y (hx : x < n) (hy : y < n) : Allowed (z (x + 1) y) (z x (y + 1)) :=
    neighbors (by omega) hy.le hx.le (by omega) (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
  have perimeter := boundary z n fun x hx y hy => by
    have a := triangle _ _ _ (H x y hx hy.le) (D x y hx hy) (V x y hx.le hy)
    have b := triangle _ _ _ (D x y hx hy) (H x (y + 1) hx (by omega)) (V (x + 1) y (by omega) hy)
    linarith
  have bottom x (hx : x ≤ n) : z x 0 ≠ 3 := by
    dsimp only [z, label]
    cases hc : color (x, 0) with
    | false => simp [Chain.start (x, 0) hx (Nat.zero_le _) hc rfl]
    | true => simp only [ite_true]; split <;> decide
  have west y (hy : y ≤ n) : z 0 y ≠ 2 := by
    dsimp only [z, label]
    cases hc : color (0, y) with
    | false => simp only [Bool.false_eq_true, ite_false]; split <;> decide
    | true => simp [Chain.start (0, y) (Nat.zero_le _) hy hc rfl]
  have east y : z n y ≠ 0 := by
    have hn : ¬ Chain n color true (n, y) := fun hp => h.1 ⟨_, hp, rfl⟩
    simp only [z, label, hn, ite_false]; split_ifs <;> decide
  have north x : z x n ≠ 1 := by
    have hn : ¬ Chain n color false (x, n) := fun hp => h.2 ⟨_, hp, rfl⟩
    simp only [z, label, hn, ite_false]; split_ifs <;> decide
  have bot := telescopes (fun x => z x 0) (fun x => -mark (z x 0) 0) n fun k hk => by
    have := bottom_flux _ _ (H k 0 hk (Nat.zero_le _)) (bottom k hk.le) (bottom _ (by omega))
    omega
  have lef := telescopes (z 0) (fun y => mark (z 0 y) 1) n fun k hk =>
    left_flux _ _ (V 0 k (Nat.zero_le _) hk) (west k hk.le) (west _ (by omega))
  have rt := telescopes (z n) (fun _ => 0) n fun k _ => by simp [flux, east]
  have tp := telescopes (fun x => z x n) (fun _ => 0) n fun k _ => by simp [flux, north]
  have corner : mark (z 0 0) 0 + mark (z 0 0) 1 = 1 := by
    have t : ∀ a : Fin 4, a ≠ 2 → a ≠ 3 → mark a 0 + mark a 1 = 1 := by decide
    exact t _ (west 0 (Nat.zero_le _)) (bottom 0 (Nat.zero_le _))
  have e0 : mark (z n 0) 0 = 0 := by simp [mark, east]
  have n1 : mark (z 0 n) 1 = 0 := by simp [mark, north]
  omega

end MathlibExt.GameTheory.Hex

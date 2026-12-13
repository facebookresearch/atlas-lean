/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-! # Subtracting one, three or four with a one-turn cooldown -/

@[expose] public section
namespace MathlibExt.GameTheory.CooldownSubtraction

/-- **Four consecutive rows of the cooldown game's mex recursion.** Players take one,
three or four tokens, but cannot repeat the preceding removal. Normal play awards the
win to the last player to move. History columns zero to three mean fresh, previous one,
previous three, and previous four respectively. In the frame at $n$, row zero is the
nimber at heap $n$; rows one through three remember preceding heaps. Four is a sentinel
for an unavailable option, never a nimber: at most three moves are legal, so the mex
is the first missing value among zero through three.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 1.4, p. 32, includes the unrestricted
menu one, three, four. The one-move cooldown and its recurrence are defined here. -/
def frame : ℕ → Fin 4 → Fin 4 → ℕ
  | 0 => fun j _ => if j=0 then 0 else 4
  | n + 1 => let f := frame n
    let row := fun k : Fin 4 =>
      let xs := [if k=1 then 4 else f 0 1, if k=2 then 4 else f 2 2, if k=3 then 4 else f 3 3]
      if 0 ∉ xs then 0 else if 1 ∉ xs then 1 else if 2 ∉ xs then 2 else 3
    ![row, f 0, f 1, f 2]

/-- **Outcomes repeat from the start, but the full nimber table does not.** In every
history column, being a losing position is five-periodic already at heap zero. From
heap five onward the rows, in residue order modulo five, are $(0,0,0,0)$,
$(2,0,2,2)$, $(3,0,2,1)$, $(1,1,1,1)$ and $(3,1,2,0)$. The fresh heaps four and nine
are both winning but have different nimbers. Five is therefore the first possible
start for this five-periodic nimber table. Moreover any period of the tail beginning
at five is divisible by five, so it cannot be shortened by reading outcomes alone in
the fresh column. No unrestricted subtraction-game formula is asserted.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 1.4, p. 32, uses ordinary subtraction.
The separate periods for outcome and value with memory are proved here. -/
theorem period :
    let T : Fin 5 → Fin 4 → ℕ :=
      ![![0, 0, 0, 0],![2, 0, 2, 2],![3, 0, 2, 1],![1, 1, 1, 1],![3, 1, 2, 0]]
    (∀ n≥5,∀ j, frame n 0 j=T (Fin.ofNat 5 n) j) ∧
      (∀ n j, frame (n + 5) 0 j=0 ↔ frame n 0 j=0) ∧
      frame 4 0 0≠frame 9 0 0 ∧ ∀ p : ℕ, (∀ n≥5, frame (n + p) 0 0=frame n 0 0) → 5∣p := by
  intro T
  have step n (eq : frame (n + 5)=frame n) : frame (n + 1 + 5)=frame (n + 1) := by
    rw [show n + 1 + 5=n + 5 + 1 by omega]
    conv_lhs => rw [frame]
    conv_rhs => rw [frame]
    rw [eq]
  have tail n (large : 8≤n) : frame (n + 5)=frame n := by
    induction n, large using Nat.le_induction with
    | base => funext i j; fin_cases i <;> fin_cases j <;> decide +kernel
    | succ n _ ih => exact step n ih
  have rows n : 5≤n → ∀ j, frame n 0 j=T (Fin.ofNat 5 n) j := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro large j; by_cases early : n<13
      · interval_cases n <;> fin_cases j <;> decide +kernel
      · have enough : 8 ≤ n - 5 := by omega
        have e := congrFun (congrFun (tail (n - 5) enough) 0) j
        rw [show n - 5 + 5=n by omega] at e
        rw [e, ih (n - 5) (by omega) (by omega)]
        have same : Fin.ofNat 5 (n - 5)=Fin.ofNat 5 n := by apply Fin.ext; dsimp; omega
        rw [same]
  refine ⟨rows, ?_, by decide +kernel, ?_⟩
  · intro n j; by_cases early : n<8
    · interval_cases n <;> fin_cases j <;> decide +kernel
    · rw [tail n (by omega)]
  · intro p isPeriod; have h := isPeriod 5 (by decide)
    rw [rows (5 + p) (by omega)] at h
    have r : ∀ i : Fin 5, T i 0=frame 5 0 0 → i=0 := by decide +kernel
    have z := congrArg Fin.val (r _ h); dsimp at z; omega

end MathlibExt.GameTheory.CooldownSubtraction

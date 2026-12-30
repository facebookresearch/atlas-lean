/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Adding an indivisible good can reduce its recipient's bargaining gain -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.NewGoodNashLoss

/-- **Utilities of a complete indivisible allocation.** Bits zero through three mark
assets going to the first bargainer; the second gets every other asset. Their additive
values on the first three are $(8,6,4)$ and $(9,9,2)$. If the fourth good is present,
it is worth $t$ and $2$ respectively. In the original market the fourth bit has no
utility and is fixed to zero when comparing allocations. Disagreement yields zero.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 12.4.4, p. 211, uses the product
of bargaining gains. The indivisible feasible allocations are defined here. -/
def gains (t : ℝ) (new : Bool) (m : Fin 16) : ℝ × ℝ :=
  let bit := m.val.testBit
  ((if bit 0 then 8 else 0) + (if bit 1 then 6 else 0) + (if bit 2 then 4 else 0)+
    (if new && bit 3 then t else 0),
   (if bit 0 then 0 else 9) + (if bit 1 then 0 else 9) + (if bit 2 then 0 else 2)+
    (if new && !bit 3 then 2 else 0))

/-- **The new good's recipient can strictly lose at the unique product optimum.** With
$t$ between zero and twelve inclusive, the original unique maximizer is mask five,
giving the first party twelve. After entry, only masks five, thirteen and twelve can
maximize: five exactly for $3t≤8$, thirteen exactly for $8≤3t$ and $t≤4$, and twelve
exactly for $4≤t$. Thus for $4<t<8$ the unique new allocation gives the recipient the
fourth asset but reduces its gain to $4+t<12$. At the lower endpoint both an improving
and a utility-reducing allocation maximize, while at the upper endpoint the recipient
recovers its old utility. All comparisons are among deterministic complete allocations.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 12.4.4, p. 211, specifies the
bargaining objective. The resource reversal and switching points are proved here. -/
theorem reversal (t : ℝ) (range : t ∈ Set.Icc 0 12) :
    let U := fun new m => (gains t new m).1 * (gains t new m).2
    let old := fun m : Fin 16 => m.val<8 ∧ ∀ j : Fin 16, j.val<8 → U false j ≤ U false m
    let best := fun m : Fin 16 => ∀ j, U true j ≤ U true m
    (∀ m, old m ↔ m=5) ∧
      (∀ m, best m ↔ (m=5 ∧ 3 * t ≤ 8) ∨ (m=13 ∧ 8 ≤ 3 * t ∧ t ≤ 4) ∨ (m=12 ∧ 4 ≤ t)) ∧
      (4<t ∧ t<8 → (∀ m, best m ↔ m=12) ∧ (12 : ℕ).testBit 3=true ∧
        (gains t true 12).1 < (gains t false 5).1) ∧
      (t=4 → best 13 ∧ best 12 ∧ (gains t true 12).1 < (gains t false 5).1 ∧
        (gains t false 5).1 < (gains t true 13).1) ∧
      (t=8 → (gains t true 12).1=(gains t false 5).1) := by
  intro U old best
  obtain ⟨lo, hi⟩ := range
  have orig (m : Fin 16) : old m ↔ m=5 := by
    constructor
    · rintro ⟨lt, opt⟩; have z := opt 5 (by decide)
      fin_cases m <;> first | rfl | (exfalso; revert lt; decide) |
          (exfalso; norm_num [U, gains, Nat.testBit] at z)
    · rintro rfl; refine ⟨by decide, ?_⟩; intro j small
      fin_cases j <;> norm_num [U, gains, Nat.testBit]
  have rule m : best m ↔ (m=5 ∧ 3 * t ≤ 8) ∨ (m=13 ∧ 8 ≤ 3 * t ∧ t ≤ 4) ∨ (m=12 ∧ 4 ≤ t) := by
    constructor
    · intro h; have a := h 5; have b := h 13; have c := h 12
      fin_cases m <;> norm_num [U, gains, Nat.testBit] at a <;>
        norm_num [U, gains, Nat.testBit] at b <;>
        norm_num [U, gains, Nat.testBit] at c <;> norm_num <;>
        first | constructor <;> linarith | linarith
    · rintro (⟨rfl, a⟩|⟨rfl, a, b⟩|⟨rfl, c⟩) j <;> fin_cases j <;>
        norm_num [U, gains, Nat.testBit] <;> linarith
  refine ⟨orig, rule, ?_, ?_, ?_⟩
  · rintro ⟨a, b⟩; refine ⟨?_, by decide, ?_⟩
    · intro m; rw [rule]; have h : ¬3 * t ≤ 8 := by linarith
      simp [h, not_le.mpr a, a.le]
    · norm_num [gains, Nat.testBit]; linarith
  · rintro rfl; norm_num [rule, gains, Nat.testBit]
  · rintro rfl; norm_num [gains, Nat.testBit]

end MathlibExt.GameTheory.NewGoodNashLoss

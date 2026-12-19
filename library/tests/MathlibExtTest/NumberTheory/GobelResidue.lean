/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GobelResidue
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace MathlibExtTest.NumberTheory.GobelResidue

open MetaMathlibExt

-- For k = 2, p = 3, r = 1 and n = 2, the residue is `some 0`, so `g_{2,2}(2)` is 3-integral.
theorem gobelSequence_two_two_two_padic_nonneg :
    0 ≤ padicValRat 3 (gobelSequence 2 2 2) := by
  have hp : Nat.Prime 3 := by decide
  have hnr : padicValNat 3 (2).factorial ≤ 1 := by decide +kernel
  have hR : gobelResidue 2 3 1 2 = some 0 := by
    rw [gobelResidue_eq_seed_two]
    repeat rw [gobelResidueWithSeed_succ]
    rw [gobelResidueWithSeed_one]
    decide +kernel
  have hR_ne : gobelResidue 2 3 1 2 ≠ none := by rw [hR]; exact Option.some_ne_none 0
  have hiff := gobelResidue_eq_none_iff 2 3 1 2 (by decide) (by decide) hp (by decide) hnr
  have hnot_neg : ¬ padicValRat 3 (gobelSequence 2 2 2) < 0 := mt hiff.mpr hR_ne
  exact le_of_not_gt hnot_neg

-- Check explicit rational values using the recurrence rather than the residue algorithm.
private theorem square_step {l n : ℕ} (hn : 1 ≤ n) {a b : ℚ}
    (ha : gobelSequence 2 l n = a) (hb : (n + 1 : ℚ) * b = a * ((n : ℚ) + a)) :
    gobelSequence 2 l (n + 1) = b := by
  apply mul_left_cancel₀ (by positivity : (n + 1 : ℚ) ≠ 0)
  simpa only [gobelSequence_succ 2 l n hn, ha, show 2 - 1 = (1 : ℕ) by decide, pow_one]
    using hb.symm

private theorem seed_two_seven : gobelSequence 2 2 7 = 3520 := by
  have h₆ := square_step (n := 5) (by decide) gobelSequence_two_two_small.2.2.2
    (b := 154) (by norm_num)
  exact square_step (n := 6) (by decide) h₆ (by norm_num)

private theorem seed_three_six : gobelSequence 2 3 6 = 247456 := by
  have h₂ := square_step (n := 1) (by decide) (gobelSequence_one 2 3) (b := 6) (by norm_num)
  have h₃ := square_step (n := 2) (by decide) h₂ (b := 16) (by norm_num)
  have h₄ := square_step (n := 3) (by decide) h₃ (b := 76) (by norm_num)
  have h₅ := square_step (n := 4) (by decide) h₄ (b := 1216) (by norm_num)
  exact square_step (n := 5) (by decide) h₅ (by norm_num)

private theorem seed_three_seven : gobelSequence 2 3 7 = 61235956672 / 7 :=
  square_step (n := 6) (by decide) seed_three_six (by norm_num)

example : ∃ z : ℤ, gobelSequence 2 3 6 = z := ⟨247456, seed_three_six⟩

example : (∃ z : ℤ, gobelSequence 2 2 7 = z) ∧ ¬ (∃ z : ℤ, gobelSequence 2 3 7 = z) := by
  refine ⟨⟨3520, seed_two_seven⟩, ?_⟩
  rintro ⟨z, hz⟩
  have h := congrArg Rat.den (seed_three_seven.symm.trans hz)
  have hden : (61235956672 / 7 : ℚ).den = 7 := by decide +kernel
  simp [hden] at h

example : 0 ≤ padicValRat 2 (gobelSequence 2 2 7) ∧
    0 ≤ padicValRat 3 (gobelSequence 2 2 7) ∧ 0 ≤ padicValRat 5 (gobelSequence 2 2 7) ∧
    0 ≤ padicValRat 7 (gobelSequence 2 2 7) ∧ padicValRat 7 (gobelSequence 2 3 7) < 0 := by
  rw [seed_two_seven, seed_three_seven]
  refine ⟨zero_le_padicValRat_of_nat 3520, zero_le_padicValRat_of_nat 3520,
    zero_le_padicValRat_of_nat 3520, zero_le_padicValRat_of_nat 3520, ?_⟩
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hnum : padicValRat 7 (61235956672 : ℚ) = 0 := by
    change padicValRat 7 ((61235956672 : ℕ) : ℚ) = 0
    rw [padicValRat.of_nat, multiplicity_eq_zero_of_not_dvd (by decide : ¬ 7 ∣ (61235956672 : ℕ))]
    rfl
  have hdenval : padicValRat 7 (7 : ℚ) = 1 := padicValRat.self (p := 7) (by decide)
  rw [padicValRat.div (by norm_num) (by norm_num), hnum, hdenval]
  decide

-- The public certificate gives the exceptional entry without any global integrality hypothesis.
example : padicValRat 7 (gobelSequence 2 3 7) < 0 :=
  (gobelSequence_seven_padic_claims.2.2.2 2 (by decide) 3 (by decide)).mpr ⟨rfl, rfl⟩

-- The seeded criterion also converts the exceptional entry's negative valuation to failure.
example : gobelResidueWithSeed 2 3 7 1 7 = none := by
  apply (gobelResidueWithSeed_eq_none_iff 2 3 7 1 (by decide) (by decide) (by decide)
    7 (by decide) (by decide +kernel)).mpr
  exact (gobelSequence_seven_padic_claims.2.2.2 2 (by decide) 3 (by decide)).mpr ⟨rfl, rfl⟩

example (h : ∀ k l : ℕ, 2 ≤ k → 2 ≤ l → ∀ n : ℕ, 1 ≤ n → n ≤ 6 →
      ∃ z : ℤ, gobelSequence k l n = z)
    (h' : ∀ k l : ℕ, 2 ≤ k → 2 ≤ l →
      ((¬ ∃ z : ℤ, gobelSequence k l 7 = z) ↔ k % 6 = 2 ∧ l % 7 = 3)) :
    padicValRat 7 (gobelSequence 2 3 7) < 0 :=
  ((gobelSequence_seven_iff_padic_claims.mp ⟨h, h'⟩).2.2.2 2 (by decide) 3 (by decide)).mpr
    ⟨rfl, rfl⟩

end MathlibExtTest.NumberTheory.GobelResidue

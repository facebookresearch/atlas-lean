/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GobelSequenceComplete
import Mathlib.Tactic.NormNum

open Filter Asymptotics MetaMathlibExt

namespace MathlibExtTest.NumberTheory.GobelSequenceComplete

/-- Positive test for `gobelSequence_padic_key_properties` (part 1) at `p = 5`, `N = 4`,
`k = 2`, `l = 2` (where `gobelSequence 2 2 4 = 10`). -/
example : 0 ≤ padicValRat 5 (gobelSequence 2 2 4) :=
  (gobelSequence_padic_key_properties 5 (by decide) 4 (by omega)).1 2 2 (by omega) (by omega)
    (by omega)

/-- Positive test for `gobelSequence_padic_key_properties` (part 3) at `p = 3`, `N = 4`,
`k₁ = 2`, `k₂ = 4`, `l = 2`, `n = 3`. -/
example :
    (0 ≤ padicValRat 3 (gobelSequence 2 2 3) ↔ 0 ≤ padicValRat 3 (gobelSequence 4 2 3)) ∧
      (0 ≤ padicValRat 3 (gobelSequence 2 2 3) →
        gobelSequence 2 2 3 - gobelSequence 4 2 3 = 0 ∨
          ((padicValNat 3 (Nat.factorial 4) : ℤ) - padicValNat 3 (Nat.factorial 3) ≤
            padicValRat 3 (gobelSequence 2 2 3 - gobelSequence 4 2 3))) := by
  have hr : padicValNat 3 (Nat.factorial 4) = 1 := by
    rw [Nat.padicValNat_def]
    exact multiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide)
  have hmod : 2 ≡ 4 [MOD (3 ^ padicValNat 3 (Nat.factorial 4)).totient] := by
    rw [hr]
    decide
  exact (gobelSequence_padic_key_properties 3 (by decide) 4 (by omega)).2.2.1 2 4 2 3
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hmod

/-- Positive test for `somos_tsum_asymptotic_expansion` at `k = 2`, `R = 1`. -/
example :
    let a : ℕ → ℝ := fun r =>
      ∑ m ∈ (Fintype.piFinset fun _ : Fin r => Finset.range (r + 1)).filter
          (fun m => ∑ j : Fin r, ((j : ℕ) + 1) * m j = r),
        ∏ j : Fin r, (1 / ((m j).factorial : ℝ)) *
          ((-1 : ℝ) ^ (j : ℕ) / ((j : ℕ) + 1) *
            ∑' i : ℕ, (i : ℝ) ^ ((j : ℕ) + 1) / (2 : ℝ) ^ i) ^ (m j)
    (fun n : ℕ => Real.exp (∑' m : ℕ, Real.log ((m + 1 : ℝ) + n) / (2 : ℝ) ^ (m + 1))
        - (n : ℝ) ^ ((1 : ℝ) / ((2 : ℕ) - 1)) * (1 + ∑ r ∈ Finset.Icc 1 1, a r / (n : ℝ) ^ r))
      =O[atTop] (fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / ((2 : ℕ) - 1)) / (n : ℝ) ^ (1 + 1)) :=
  somos_tsum_asymptotic_expansion 2 (by omega) _ (fun _ => rfl) 1

/-- Positive test for `gobelSequence_residues_singleton_or_injective` at `p = 5`, `k = 2`,
`l = 2`, `r = 2` (where `g_{2,2}(3) = 5` gives a nonzero residue modulo `25`). -/
example :
    ((Finset.Ico 1 5).filter (fun n => gobelSequence 2 2 n = 0 ∨
          ((2 : ℤ) - 1 ≤ padicValRat 5 (gobelSequence 2 2 n)))).image
        (fun n => ratResidue (5 ^ 2) (gobelSequence 2 2 n)) = {0} ∨
      (((Finset.Ico 1 5).filter (fun n => gobelSequence 2 2 n = 0 ∨
          ((2 : ℤ) - 1 ≤ padicValRat 5 (gobelSequence 2 2 n)))).image
        (fun n => ratResidue (5 ^ 2) (gobelSequence 2 2 n))).card =
      ((Finset.Ico 1 5).filter (fun n => gobelSequence 2 2 n = 0 ∨
          ((2 : ℤ) - 1 ≤ padicValRat 5 (gobelSequence 2 2 n)))).card :=
  gobelSequence_residues_singleton_or_injective 5 (by decide) 2 2 2
    (by omega) (by omega) (by omega)

/-- Negative boundary test: dropping `N < p` in part (1) of `gobelSequence_padic_key_properties`
fails at `p = 7`, `N = 7`, `k = 2`, `l = 3`, where all other hypotheses hold but
`gobelSequence 2 3 7 = 61235956672 / 7` has `7`-adic valuation `-1 < 0`. -/
example :
    Nat.Prime 7 ∧ 1 ≤ (7 : ℕ) ∧ 1 ≤ (2 : ℕ) ∧ 1 ≤ (3 : ℕ) ∧
      ¬ (0 ≤ padicValRat 7 (gobelSequence 2 3 7)) := by
  refine ⟨by decide, by omega, by omega, by omega, ?_⟩
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hval : gobelSequence 2 3 7 = (61235956672 : ℚ) / 7 := by
    norm_num [gobelSequence]
  rw [hval, padicValRat.div (by norm_num) (by norm_num)]
  have hden : padicValRat 7 (7 : ℚ) = 1 := by
    rw [show (7 : ℚ) = ((7 : ℕ) : ℚ) by norm_num, padicValRat.self (by decide)]
  have hnum : padicValRat 7 (61235956672 : ℚ) = 0 := by
    rw [show (61235956672 : ℚ) = ((61235956672 : ℕ) : ℚ) by norm_num, padicValRat.of_nat,
      multiplicity_eq_zero_of_not_dvd (by decide), Nat.cast_zero]
  rw [hnum, hden]
  norm_num

end MathlibExtTest.NumberTheory.GobelSequenceComplete

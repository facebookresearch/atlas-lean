/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Group.ForwardDiff
import
  MathlibExt.NumberTheory.Recurrences.EulerFunctionLinearRecurrenceCardTotientSigmaInequalityFailsLeDivLog

/-!
# Counting indices where either arithmetic inequality fails
-/

namespace MathlibExtTest.NumberTheory.Recurrences
namespace EulerFunctionLinearRecurrenceCardTotientSigmaInequalityFailsLeDivLog

open Filter Finset ArithmeticFunction

/-- A geometric sequence with both kinds of exception already at the second term. -/
private def U (n : ℕ) : ℤ := 6 * 2 ^ n

example : ((Nat.totient (U 2).natAbs : ℕ) : ℤ) < |U (Nat.totient 2)| ∧
    |U (sigma 1 2)| < ((sigma 1 (U 2).natAbs : ℕ) : ℤ) := by
  decide

private lemma not_polynomial :
    ¬ ∃ P : Polynomial ℚ, ∀ᶠ n in atTop, ((|U n| : ℤ) : ℚ) = P.eval (n : ℚ) := by
  rintro ⟨P, hP⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp hP
  have h (k n : ℕ) (hn : N ≤ n) :
      (fwdDiff (1 : ℚ))^[k] (fun x => P.eval x) n = 6 * 2 ^ n := by
    induction k generalizing n with
    | zero =>
      simpa [U, abs_mul, abs_pow] using (hN n hn).symm
    | succ k ih =>
      rw [Function.iterate_succ_apply', fwdDiff, ← Nat.cast_succ, ih (n + 1) (by omega),
        ih n hn, pow_succ]
      ring
  have hz := Polynomial.fwdDiff_iter_eq_zero_of_degree_lt (Nat.lt_succ_self P.natDegree)
  have ht := h (P.natDegree + 1) N le_rfl
  rw [hz, Pi.zero_apply] at ht
  exact (by positivity : (0 : ℚ) < 6 * 2 ^ N).ne ht

example :
    ∃ C : ℝ, ∀ᶠ x : ℝ in atTop,
      (((Icc 1 ⌊x⌋₊).filter fun n =>
        ((Nat.totient (U n).natAbs : ℕ) : ℤ) < |U (Nat.totient n)| ∨
          |U (sigma 1 n)| < ((sigma 1 (U n).natAbs : ℕ) : ℤ)).card : ℝ) ≤
        C * x / Real.log x := by
  let E : LinearRecurrence ℤ := ⟨1, fun _ => 2⟩
  have hU : E.IsSolution (fun n => U (n + 1)) := by
    intro n
    simp [E, U]
    ring
  have hmin : ∀ F : LinearRecurrence ℤ, F.IsSolution (fun n => U (n + 1)) →
      E.order ≤ F.order := by
    rintro ⟨k, c⟩ hk
    change 1 ≤ k
    by_contra! he
    obtain rfl : k = 0 := by omega
    have hz := hk 0
    norm_num [U] at hz
  have root (a : ℂ) (ha : (E.charPoly.map (Int.castRingHom ℂ)).IsRoot a) : a = 2 := by
    simpa [E, LinearRecurrence.charPoly, Fin.sum_univ_one, Polynomial.IsRoot,
      ← Polynomial.C_mul_X_pow_eq_monomial, sub_eq_zero] using ha
  obtain ⟨x₀, C, h⟩ := MetaMathlibExt.card_totient_sigma_inequality_fails_le_div_log
    E U hU hmin (fun a b ha hb => by rw [root a ha, root b hb]; simp) not_polynomial
  refine ⟨C + C, ?_⟩
  filter_upwards [eventually_ge_atTop x₀] with x hx
  obtain ⟨hφ, hσ⟩ := h x hx
  rw [filter_or, add_mul, add_div]
  refine le_trans ?_ (add_le_add hφ hσ)
  exact_mod_cast card_union_le _ _

end EulerFunctionLinearRecurrenceCardTotientSigmaInequalityFailsLeDivLog
end MathlibExtTest.NumberTheory.Recurrences

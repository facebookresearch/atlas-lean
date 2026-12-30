/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Degree.Monomial
import Mathlib.Algebra.Polynomial.Derivative

/-!
# Multiplicity at a nonzero point of a sparse polynomial

Subtracting the value at a point changes at most the constant term. We count the other
terms using the support with exponent zero removed.
-/

open Polynomial Finset

namespace SparseMultiplicity

variable {K : Type*} [Field K]

private lemma coeff_lower (p : K[X]) (m j : ℕ) :
    (X * derivative p - C (m : K) * p).coeff j = ((j : K) - m) * p.coeff j := by
  cases j with
  | zero => simp
  | succ j =>
    rw [coeff_sub, coeff_X_mul, coeff_derivative, coeff_C_mul, Nat.cast_succ, sub_mul,
      mul_comm (p.coeff (j + 1))]

private lemma sparse [CharZero K] (p : K[X]) (hp : p ≠ 0) (b : K) (hb : b ≠ 0) (n : ℕ)
    (h : (X - C b) ^ n ∣ p) : n < p.support.card := by
  induction n generalizing p with
  | zero => exact card_pos.mpr (Polynomial.support_nonempty.mpr hp)
  | succ n ih =>
    obtain ⟨m, hm⟩ := Polynomial.support_nonempty.mpr hp
    let q := X * derivative p - C (m : K) * p
    -- Characteristic zero ensures that only the term of exponent m disappears.
    have hs : q.support = p.support.erase m := by
      ext j
      dsimp only [q]
      rw [mem_support_iff, coeff_lower, mul_ne_zero_iff, sub_ne_zero, mem_erase, mem_support_iff]
      simp
    have hc : q.support.card + 1 = p.support.card := by rw [hs, card_erase_add_one hm]
    -- A single nonzero monomial cannot vanish at b.
    have hq : q ≠ 0 := by
      intro hz
      have h1 : p.support.card = 1 := by simpa [hz] using hc.symm
      have he : p.eval b = 0 := dvd_iff_isRoot.mp ((dvd_pow_self _ n.succ_ne_zero).trans h)
      rw [← C_mul_X_pow_eq_self h1.le, eval_mul, eval_C, eval_pow, eval_X] at he
      exact mul_ne_zero (leadingCoeff_ne_zero.mpr hp) (pow_ne_zero _ hb) he
    have hd : (X - C b) ^ n ∣ derivative p := pow_sub_one_dvd_derivative_of_pow_dvd h
    have hl : (X - C b) ^ n ∣ q := dvd_sub (dvd_mul_of_dvd_right hd _)
      (dvd_mul_of_dvd_right ((pow_dvd_pow _ n.le_succ).trans h) _)
    rw [← hc]
    exact Nat.succ_lt_succ (ih q hq hl)

/-- **Hajós's multiplicity bound.** Over an algebraically closed field of characteristic zero,
let `p` have exactly `r ≥ 1` nonconstant terms with nonzero coefficients. Its constant term
is unrestricted. At a nonzero point `b`, the multiplicity of `b` as a root of `p - C (p.eval b)`
is the greatest natural number `j` for which `(X - C b) ^ j` divides this polynomial. This
multiplicity is at most `r`.
The greatest-exponent description uses `Polynomial.pow_rootMultiplicity_dvd` and
`Polynomial.le_rootMultiplicity_iff`.
Algebraic closure is retained to match the stated setting but is not used in the proof,
since the nonzero point already belongs to the field.

Source: [C. Fuchs and U. Zannier, *Composite rational functions expressible with few terms*
(Lemma 2.1 and the following comment, pp. 181–182)][fuchs2012composite] (not read; unverified). -/
public lemma bound [CharZero K] [_algClosed : IsAlgClosed K] (p : K[X]) (b : Kˣ) (r : ℕ)
    (hr : 1 ≤ r) (hc : (p.support.erase 0).card = r) :
    IsGreatest {j : ℕ | (X - C (b : K)) ^ j ∣ p - C (p.eval (b : K))}
      (rootMultiplicity (b : K) (p - C (p.eval (b : K)))) ∧
    rootMultiplicity (b : K) (p - C (p.eval (b : K))) ≤ r := by
  let q := p - C (p.eval (b : K))
  have hcard : (q.support.erase 0).card = r := by
    rw [← hc]
    congr 1
    ext j
    cases j <;> simp [q]
  have hq : q ≠ 0 := by
    intro hz
    have := hr.trans hcard.ge
    simp [hz] at this
  have hd := pow_rootMultiplicity_dvd q (b : K)
  refine ⟨⟨hd, fun _ h => (le_rootMultiplicity_iff hq).mpr h⟩, ?_⟩
  have hlt := sparse q hq (b : K) b.ne_zero _ hd
  exact (Nat.le_sub_one_of_lt hlt).trans (pred_card_le_card_erase.trans hcard.le)

end SparseMultiplicity

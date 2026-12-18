/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.CharP.Reduced
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.Ring

/-!
# A positive-characteristic counterexample to Skolem–Mahler–Lech

The difference of powers of $t+1$ and $t$ satisfies a binary recurrence. Its level set at
one is infinite but contains no infinite arithmetic progression of positive difference.

## References

* M. Baker, *Algebraic Number Theory Course Notes*, rev. February 23, 2022, Remark 5.51,
  p. 136, <https://sites.google.com/view/mattbakermath/publications>.
-/

namespace MathlibExt.NumberTheory

open Polynomial

private lemma poly_iff (p : ℕ) [hp : Fact p.Prime] (n : ℕ) :
    ((X+1 : (ZMod p)[X])^n = X^n+1) ↔ ∃ k : ℕ, n = p^k := by
  constructor
  · induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro he
      by_cases h0 : n = 0
      · subst n; simp at he
      by_cases h1 : n = 1
      · exact ⟨0, h1⟩
      have hc := congrArg (fun P : (ZMod p)[X] ↦ P.coeff 1) he
      have hpdiv : p ∣ n := (ZMod.natCast_eq_zero_iff ..).mp (by
        simpa [coeff_X_add_one_pow, coeff_add, coeff_X_pow, Ne.symm h1, coeff_one] using hc)
      obtain ⟨m, hm⟩ := hpdiv
      have hmpos : 0 < m := by by_contra! hh; rw [show m=0 by omega, mul_zero] at hm; contradiction
      have hm' : m < n := by nlinarith [hp.out.two_le, Nat.mul_le_mul_right m hp.out.two_le]
      have hf : (X+1 : (ZMod p)[X])^m = X^m+1 := by
        apply frobenius_inj _ p
        change ((X+1)^m)^p = (X^m+1)^p
        rw [add_pow_char (X^m : (ZMod p)[X]) 1 p, one_pow, ← pow_mul, ← pow_mul,
          Nat.mul_comm m p, ← hm]; exact he
      obtain ⟨k,hk⟩ := ih m hm' hf
      exact ⟨k+1, by rw [hm,hk,pow_succ,mul_comm]⟩
  · rintro ⟨k,rfl⟩; rw [add_pow_char_pow, one_pow]

/-- **Failure of the characteristic-zero recurrence conclusion over a function field.** In
$\mathbb F_p(t)$ put $a_n=(t+1)^n-t^n$. It satisfies a linear recurrence of order two, and
$a_n=1$ exactly when $n$ is a power of $p$. This level set is infinite and contains no
infinite arithmetic progression of positive common difference.

Source: M. Baker, *Algebraic Number Theory Course Notes*, rev. February 23, 2022, Remark 5.51,
p. 136, <https://sites.google.com/view/mattbakermath/publications>. The explicit recurrence
and the assertion about arithmetic progressions are derived here. -/
public theorem frobenius_recurrence_counterexample (p : ℕ) [hp : Fact p.Prime] :
    let t := RatFunc.X (K := ZMod p)
    let a := fun n : ℕ ↦ (t+1)^n-t^n
    (∀ n, a (n+2) = (2*t+1)*a (n+1)-t*(t+1)*a n) ∧
      (∀ n, a n = 1 ↔ ∃ k : ℕ, n = p^k) ∧ {n | a n = 1}.Infinite ∧
      ∀ b d : ℕ, 0 < d → ¬∀ k : ℕ, a (b+k*d) = 1 := by
  let t := RatFunc.X (K := ZMod p)
  let a := fun n : ℕ ↦ (t+1)^n-t^n
  have hiff (n : ℕ) : a n = 1 ↔ ∃ k : ℕ, n = p^k := by
    rw [← poly_iff p, ← (RatFunc.algebraMap_injective (ZMod p)).eq_iff]
    simp only [a, t, sub_eq_iff_eq_add, map_pow, map_add, map_one, RatFunc.algebraMap_X]
    rw [add_comm 1]
  refine ⟨fun n ↦ ?_, hiff, ?_, ?_⟩
  · dsimp only [a]; simp only [pow_succ]; ring
  · have he : {n | a n = 1} = Set.range (fun k : ℕ ↦ p^k) := by ext n; simpa [eq_comm] using hiff n
    rw [he]; exact Set.infinite_range_of_injective (pow_right_strictMono₀ hp.out.one_lt).injective
  · intro b d hd H
    obtain ⟨k,hk⟩ := (hiff _).mp (H 2)
    obtain ⟨j,hj⟩ := (hiff _).mp (H 3)
    have hlt : k < j := (pow_right_strictMono₀ hp.out.one_lt).lt_iff_lt.mp (by omega)
    have hle : p^(k+1) ≤ p^j := (pow_right_strictMono₀ hp.out.one_lt).monotone hlt
    rw [pow_succ, ← hk, ← hj] at hle
    nlinarith [hp.out.two_le, mul_nonneg (Nat.zero_le (b+2*d)) (Nat.zero_le (p-2)),
      Nat.mul_le_mul_left (b+2*d) hp.out.two_le]

end MathlibExt.NumberTheory

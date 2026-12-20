/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Tactic.LinearCombination

/-! # Integer addition by divisibility of Laurent polynomials -/

namespace LaurentPolynomial

/-- For any integers $u,v,w$, the Laurent polynomial $X^u + X^v - X^w - 1$ in
$\mathbb{Z}[X,X^{-1}]$ is divisible by $(X-1)^2$ if and only if $w = u+v$.

Source: [R. Dong, *Linear equations with monomial constraints and decision problems in
abelian-by-cyclic groups*, SODA 2025 (arXiv:2406.08480v3, §3, Lemma 3.3, p. 7)
(not read; unverified)][dong2025linear]. -/
public theorem T_sub_one_sq_dvd_iff_add (u v w : ℤ) :
    (T 1 - 1 : ℤ[T;T⁻¹]) ^ 2 ∣ T u + T v - T w - 1 ↔ w = u + v := by
  -- The quotient of X^n - 1 by X - 1 takes the value n at 1, even for n < 0.
  have factor (n : ℤ) : ∃ q : ℤ[T;T⁻¹], T n - 1 = (T 1 - 1) * q ∧
      eval₂ (RingHom.id ℤ) 1 q = n := by
    induction n using Int.induction_on with
    | zero => exact ⟨0, by simp⟩
    | succ n ih =>
      obtain ⟨q, hq, he⟩ := ih
      refine ⟨q + T n, ?_, by simp [he]⟩
      rw [T_add]
      linear_combination hq
    | pred n ih =>
      obtain ⟨q, hq, he⟩ := ih
      refine ⟨q - T (-↑n - 1), ?_, by simp [he]⟩
      rw [mul_sub, ← hq, sub_mul, ← T_add, add_comm (1 : ℤ), sub_add_cancel, one_mul]
      ring
  obtain ⟨p, hp, ep⟩ := factor u
  obtain ⟨q, hq, eq⟩ := factor v
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨r, hr, er⟩ := factor w
    have hne : (T 1 - 1 : ℤ[T;T⁻¹]) ≠ 0 := by
      apply sub_ne_zero.mpr
      intro h
      simpa only [degree_T, WithBot.coe_eq_coe, one_ne_zero] using
        congrArg degree (h.trans T_zero.symm)
    have h : p + q - r = (T 1 - 1) * s := by
      apply mul_left_cancel₀ hne
      linear_combination hs - hp - hq + hr
    simpa [ep, eq, er, sub_eq_zero, eq_comm] using congrArg (eval₂ (RingHom.id ℤ) 1) h
  · rintro rfl
    -- For w = u + v the numerator is -(X^u - 1)(X^v - 1).
    refine ⟨-(p * q), ?_⟩
    rw [T_add, sub_eq_iff_eq_add.mp hp, sub_eq_iff_eq_add.mp hq]
    ring

end LaurentPolynomial

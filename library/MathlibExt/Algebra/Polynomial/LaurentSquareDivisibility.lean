/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Laurent

import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.Ring

/-!
# Squaring and negation by Laurent divisibility

Factor out $X-1$ and evaluate the quotient at $1$ to recover $u+w$. When this
vanishes, a product of first differences reveals the quadratic constraint.
-/

namespace LaurentPolynomial

/-- For integers $u,v,w$, the Laurent polynomial $X^u+(1-X)X^v+X^w+X-3$ in
$\mathbb Z[X,X^{-1}]$ is divisible by $(X-1)^3$ if and only if $v=u^2$ and $w=-u$.

Source: [R. Dong, *Linear equations with monomial constraints and decision problems in
abelian-by-cyclic groups*
(arXiv:2406.08480v3, §3, Lemma 3.2, p. 7)][dong2025linear] (not read; unverified). -/
public theorem T_sub_one_pow_three_dvd_iff_sq_and_neg (u v w : ℤ) :
    (T 1 - 1 : ℤ[T;T⁻¹]) ^ 3 ∣ T u + (1 - T 1) * T v + T w + T 1 - 3 ↔
      v = u ^ 2 ∧ w = -u := by
  let d : ℤ[T;T⁻¹] := T 1 - 1
  let e := eval₂ (RingHom.id ℤ) 1
  have eT (n : ℤ) : e (T n) = 1 := by simp [e]
  have ed : e d = 0 := by simp [e, d]
  have hd : d ≠ 0 := by
    apply sub_ne_zero.mpr
    intro h
    have h' := congrArg (fun p : ℤ[T;T⁻¹] => p.coeff 1) h
    simp [← T_zero] at h'
  have root (p : ℤ[T;T⁻¹]) : d ∣ p ↔ e p = 0 := by
    refine ⟨fun h => by simpa [ed] using map_dvd e h, ?_⟩
    induction p using LaurentPolynomial.induction_on_mul_T with
    | mul_T p n =>
      intro h
      have hp : Polynomial.X - Polynomial.C 1 ∣ p := by
        rw [Polynomial.dvd_iff_isRoot]
        simpa [e, Polynomial.IsRoot] using h
      exact dvd_mul_of_dvd_left (by simpa [d] using map_dvd Polynomial.toLaurent hp) _
  -- The geometric quotient takes value n at one, including for negative n.
  have geom (n : ℤ) : ∃ p : ℤ[T;T⁻¹], T n - 1 = d * p ∧ e p = n := by
    induction n using Int.induction_on with
    | zero => exact ⟨0, by simp⟩
    | succ n ih =>
      obtain ⟨p, hp, ep⟩ := ih
      refine ⟨p + T n, ?_, by rw [map_add, ep, eT]⟩
      rw [T_add, mul_add, ← hp]
      unfold d
      ring
    | pred n ih =>
      obtain ⟨p, hp, ep⟩ := ih
      refine ⟨p - T (-n - 1), ?_, by rw [map_sub, ep, eT]⟩
      rw [mul_sub, ← hp]
      unfold d
      rw [sub_mul, ← T_add, add_sub_cancel]
      ring
  obtain ⟨a, ha, ea⟩ := geom u
  obtain ⟨b, hb, eb⟩ := geom v
  obtain ⟨c, hc, ec⟩ := geom w
  obtain ⟨s, hs, es⟩ := geom (u + w)
  -- Separate the linear term from a product of two first differences.
  have factor : T u + (1 - T 1) * T v + T w + T 1 - 3 = d * (s - d * (a * c + b)) := by
    calc
      _ = (T (u + w) - 1) - (T u - 1) * (T w - 1) - d * (T v - 1) := by
        rw [T_add]
        unfold d
        ring
      _ = _ := by rw [ha, hb, hc, hs]; ring
  rw [factor, pow_succ' d 2, mul_dvd_mul_iff_left hd]
  by_cases hw : w = -u
  · have hs0 : s = 0 := by
      apply mul_left_cancel₀ hd
      rw [← hs, hw, add_neg_cancel, T_zero, sub_self, mul_zero]
    rw [hs0, zero_sub, dvd_neg, sq, mul_dvd_mul_iff_left hd, root, map_add, map_mul, ea, eb, ec]
    simp [hw, sq, neg_add_eq_zero, eq_comm]
  · simp only [hw, and_false, iff_false]
    intro h
    rw [sq] at h
    have hzero := (root _).mp (dvd_of_mul_right_dvd h)
    rw [map_sub, map_mul, es, ed, zero_mul, sub_zero] at hzero
    exact hw (eq_neg_of_add_eq_zero_right hzero)

end LaurentPolynomial

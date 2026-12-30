/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.NumberTheory.Padics.RingHoms
import MathlibExt.Algebra.Polynomial.Taylor

/-! # The linear term at the next p-adic precision -/

@[expose] public section

open Polynomial

namespace PrecisionStep

/-- **The linear term at the next $p$-adic precision.** For a prime $p$, an integer $n\ge 1$,
a polynomial $f\in\mathbb Z_p[T]$ with formal derivative $f'$, and any $a,t\in\mathbb Z_p$,

$$
f(a+p^n t)\equiv f(a)+p^n f'(a)t\pmod{p^{n+1}}.
$$

Neither a root condition on $a$ nor a unit condition on $f'(a)$ is required.

Source: [Keith Conrad, *Hensel’s Lemma* (expository notes, PDF dated 29 March 2026,
§2, proof of Theorem 2.1, p. 2, (2.2) for arbitrary arguments and (2.3) for the increment
pⁿ t)][conrad2026hensel] (not read; unverified). -/
lemma reduce (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : 1 ≤ n) (f : Polynomial ℤ_[p])
    (a t : ℤ_[p]) :
    PadicInt.toZModPow (n + 1) (f.eval (a + (p : ℤ_[p]) ^ n * t)) =
      PadicInt.toZModPow (n + 1) (f.eval a + (p : ℤ_[p]) ^ n * f.derivative.eval a * t) := by
  obtain ⟨g, hg, -⟩ := existsUnique_taylor_remainder f a
  have h := congrArg (eval (a + (p : ℤ_[p]) ^ n * t)) hg
  simp only [eval_add, eval_C, eval_mul, eval_pow, eval_sub, eval_X, add_sub_cancel_left] at h
  have hd : (p : ℤ_[p]) ^ (n + 1) ∣ ((p : ℤ_[p]) ^ n * t) ^ 2 := by
    rw [mul_pow, ← pow_mul]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow,
    Ideal.mem_span_singleton, h, mul_left_comm (f.derivative.eval a),
    ← mul_assoc ((p : ℤ_[p]) ^ n) (f.derivative.eval a), add_sub_cancel_left]
  exact dvd_mul_of_dvd_right hd _

end PrecisionStep

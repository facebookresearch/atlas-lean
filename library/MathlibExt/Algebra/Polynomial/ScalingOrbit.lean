/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.GroupTheory.OrderOfElement

/-! # Values of a polynomial fixed by a scalar dilation -/

open Polynomial

namespace ScalingOrbit

private theorem eval_powers {R : Type*} [CommSemiring R] (a : R) (f : R[X])
    (h : f.comp (C a * X) = f) :
    (∀ x, f.eval (a * x) = f.eval x) ∧ ∀ i : ℕ, f.eval (a ^ i) = f.eval 1 := by
  have step (x : R) : f.eval (a * x) = f.eval x := by
    simpa only [eval_comp, eval_C_mul, eval_X] using congrArg (eval x) h
  refine ⟨step, fun i => ?_⟩
  have fixed : (fun x => f.eval x) ∘ (a * ·) = fun x => f.eval x := funext step
  simpa only [Function.comp_apply, mul_left_iterate_apply_one] using
    congrFun (Function.iterate_invariant fixed i) 1

/-- Let `a ≠ 1` be a unit of a finite field `K`. If `f(aX) = f(X)` as polynomials, then
`f(a x) = f(x)` for every `x` in `K` and `f(a ^ i) = f(1)` for `0 ≤ i < orderOf a`.
Finiteness and `a ≠ 1` specify the nontrivial finite orbit.
The proof does not use finiteness, nonidentity, or the bound on the exponent.

Source: [Lucas Reis, *The action of GL₂(𝔽q) on irreducible polynomials over 𝔽q*
(arXiv:1608.03915v2, 2016, §3.1, pp. 5–6,
proof of Theorem 3 on p. 6)][reis2018action] (not read; unverified).

Source: [Lucas Reis, *The action of GL₂(𝔽q) on irreducible polynomials over 𝔽q, revisited*
(Journal of Pure and Applied Algebra 222 (2018),
1087–1094)][reis2018action] (not read; unverified). -/
public theorem invariant {K : Type*} [Field K] [_finite : Finite K] (a : Kˣ) (_ha : a ≠ 1)
    (f : K[X]) (h : f.comp (C (a : K) * X) = f) :
    (∀ x, f.eval ((a : K) * x) = f.eval x) ∧
      ∀ i : ℕ, i < orderOf a → f.eval ((a : K) ^ i) = f.eval 1 := by
  obtain ⟨step, powers⟩ := eval_powers (a : K) f h
  exact ⟨step, fun i _ => powers i⟩

end ScalingOrbit

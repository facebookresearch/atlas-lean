/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Order.Nat
import Mathlib.Order.Preorder.Finite

/-!
# First repetition in a quadratic critical orbit

The orbit includes the critical point at index zero, but the search for equal images
starts at index one. No irreducibility assumption on the iterates is needed.
-/

@[expose] public noncomputable section

namespace Polynomial

variable {K : Type*} [Field K] (a b c : K)

/-- For $f(X)=aX^2+bX+c$ over a field of characteristic different from two with $a\ne 0$,
$x_n$ is the value of the $n$-fold compositional iterate of $f$ at $-b/(2a)$, starting with
the identity at $n=0$. The nonvanishing hypotheses ensure that this starting point is the
unique zero of the derivative, though the formula alone can be evaluated without them.

Source: [A. Ostafe and I. E. Shparlinski, *On the length of critical orbits of stable
quadratic polynomials*
(arXiv:0909.3972v3, §1, pp. 1–2) (not read; unverified)][ostafeShparlinski2010critical]. -/
def quadraticCriticalImage (_ha : a ≠ 0) (_h₂ : (2 : K) ≠ 0) (n : ℕ) : K :=
  ((C a * X ^ 2 + C b * X + C c).comp^[n] X).eval (-b / (2 * a))

variable (ha : a ≠ 0) (h₂ : (2 : K) ≠ 0)

/-- For a quadratic $aX^2+bX+c$ with $a\ne 0$ over a field of characteristic different from
two, the derivative vanishes exactly at the zeroth critical image $-b/(2a)$. -/
theorem eval_derivative_quadratic_eq_zero_iff (x : K) :
    (derivative (C a * X ^ 2 + C b * X + C c)).eval x = 0 ↔
      x = quadraticCriticalImage a b c ha h₂ 0 := by
  simp only [derivative_add, derivative_C_mul_X_sq, derivative_C_mul_X, derivative_C,
    add_zero, eval_add, eval_mul, eval_C, eval_X, quadraticCriticalImage,
    Function.iterate_zero_apply]
  rw [add_eq_zero_iff_eq_neg, eq_div_iff (mul_ne_zero h₂ ha), mul_comm a, mul_comm x]

variable [Finite K]

open scoped Classical in
/-- Let $f(X)=aX^2+bX+c$ over a finite field of odd order, with $a\ne 0$. Write
$x_n=f^{\circ n}(-b/(2a))$, taking the zeroth iterate to be the identity. The repetition
index $t_f$ is the least $t\ge 2$ such that $x_t=x_s$ for some $1\le s<t$.
A return to $x_0$ alone does not count.

Source: [A. Ostafe and I. E. Shparlinski, *On the length of critical orbits of stable
quadratic polynomials*
(arXiv:0909.3972v3, §1, pp. 1–2) (not read; unverified)][ostafeShparlinski2010critical]. -/
def quadraticCriticalRepeatIndex : ℕ :=
  Nat.find (p := fun t ↦ 2 ≤ t ∧ ∃ s, 1 ≤ s ∧ s < t ∧
      quadraticCriticalImage a b c ha h₂ t = quadraticCriticalImage a b c ha h₂ s) (by
    obtain ⟨i, j, hij, heq⟩ := Set.finite_univ.exists_lt_map_eq_of_forall_mem
      (f := fun n : ℕ ↦ quadraticCriticalImage a b c ha h₂ (n + 1)) (fun _ ↦ Set.mem_univ _)
    exact ⟨j + 1, by omega, i + 1, Nat.succ_pos i, Nat.succ_lt_succ hij, heq.symm⟩)

/-- Let $f(X)=aX^2+bX+c$ with $a\ne 0$ over a finite field of odd order. Among the
images $x_n=f^{\circ n}(-b/(2a))$ with $n\ge 1$, some pair $x_s=x_t$ has $s<t$,
and $t_f$ is the least possible later index $t$.

This is a corollary of `Nat.isLeast_find` for the positive-index collision predicate. -/
theorem isLeast_quadraticCriticalRepeatIndex :
    IsLeast {t : ℕ | 2 ≤ t ∧ ∃ s, 1 ≤ s ∧ s < t ∧
      quadraticCriticalImage a b c ha h₂ t = quadraticCriticalImage a b c ha h₂ s}
      (quadraticCriticalRepeatIndex a b c ha h₂) := by
  classical
  unfold quadraticCriticalRepeatIndex
  exact Nat.isLeast_find _

end Polynomial

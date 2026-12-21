/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.MvPolynomial.PolynomialAlongLines
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Tactic.ComputeDegree

/-!
# Tests for functions polynomial of bounded degree along lines
-/

set_option autoImplicit false

@[expose] public section

namespace PolynomialAlongLinesTest

open MetaMathlibExt

/-- The second coordinate of `ℚ × ℚ` is linear along every line, so it is given by a polynomial of
degree at most `1` in each variable on every affine family. -/
example (v : Fin 2 → ℚ × ℚ) (w : ℚ × ℚ) :
    ∃ P : MvPolynomial (Fin 2) ℚ, (∀ i, P.degreeOf i ≤ 1) ∧
      ∀ x : Fin 2 → ℚ, (∑ i, x i • v i + w).2 = MvPolynomial.eval x P := by
  refine exists_mvPolynomial_eval_eq_of_forall_line 1 (fun u : ℚ × ℚ => u.2) (fun v w => ?_) 2 v w
  refine ⟨Polynomial.C v.2 * Polynomial.X + Polynomial.C w.2, ?_, fun x => ?_⟩
  · compute_degree!
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X]
    ring

#check @exists_mvPolynomial_eval_eq_of_forall_line

end PolynomialAlongLinesTest

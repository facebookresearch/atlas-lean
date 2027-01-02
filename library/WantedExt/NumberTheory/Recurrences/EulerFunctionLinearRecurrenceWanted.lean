/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import Mathlib.Algebra.LinearRecurrence
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import MathlibExt.NumberTheory.RoughNumberSieve
public import MathlibExt.NumberTheory.Recurrences.EulerFunctionLinearRecurrence
public import MathlibExt.NumberTheory.Recurrences.EulerFunctionLinearRecurrenceCardAbsLeDominantRootPowLeSqrt
public import MathlibExt.NumberTheory.Recurrences.EulerFunctionLinearRecurrenceCardTotientSigmaInequalityFailsLeDivLog

/-!
Statements from Luca and Manape on the Euler function of linearly recurrent sequences.

A sequence `(U_n)_{n ≥ 1}` is encoded as `U : ℕ → R` whose shift `fun n => U (n + 1)` solves a
Mathlib `LinearRecurrence R` `E`; `U 0` is unused. Following the paper, `E` is taken of minimal
order, and nondegeneracy says that `0` is not a root of the characteristic polynomial and no
quotient of two distinct roots is a root of unity.
-/

namespace MetaMathlibExt

@[expose] public section

open Filter

/-- **Schmidt's bound on the zeros of a linear recurrence.** Let $(U_n)_{n \ge 1}$ be a sequence
of complex numbers satisfying $U_{m+k} = c_0 U_m + c_1 U_{m+1} + \dots + c_{k-1} U_{m+k-1}$ for
all $m \ge 1$, with complex coefficients $c_i$, where the order $k$ of this recurrence is minimal
among all linear recurrences with complex coefficients satisfied by $(U_n)_{n \ge 1}$, and
$k \ge 2$. Suppose the recurrence is nondegenerate: no root of its characteristic polynomial
$X^k - c_{k-1} X^{k-1} - \dots - c_0$ is $0$, and no quotient of two distinct roots is a root of
unity. Then $U_n = 0$ for only finitely many $n \ge 1$, and there are at most
$\exp(\exp(\exp(3k \log k)))$ such $n$.

Source: Florian Luca and Makoko Campbell Manape, *On the Euler Function of Linearly Recurrence
Sequences*, Fibonacci Quarterly 62 (2024), Article 62-4/luca09162024rev2,
Theorem 3 (`fq-2024-luca09162024rev2-thm-3`), quoted from Schmidt. -/
public theorem_wanted zero_set_card_le_exp_exp_exp (E : LinearRecurrence ℂ) (U : ℕ → ℂ)
    (hU : E.IsSolution (fun n => U (n + 1)))
    (hmin : ∀ E' : LinearRecurrence ℂ, E'.IsSolution (fun n => U (n + 1)) → E.order ≤ E'.order)
    (hnd : ∀ α β : ℂ, E.charPoly.IsRoot α → E.charPoly.IsRoot β →
      α ≠ 0 ∧ (α ≠ β → ∀ m : ℕ, 0 < m → (α / β) ^ m ≠ 1))
    (hk : 2 ≤ E.order) :
    {n : ℕ | 1 ≤ n ∧ U n = 0}.Finite ∧
      ({n : ℕ | 1 ≤ n ∧ U n = 0}.ncard : ℝ) ≤
        Real.exp (Real.exp (Real.exp (3 * E.order * Real.log E.order)))

end

end MetaMathlibExt

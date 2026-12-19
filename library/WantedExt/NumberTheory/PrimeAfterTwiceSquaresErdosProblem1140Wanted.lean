/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Integers `n` with `n - 2x²` prime for all small `x` (Erdős Problem 1140)

Erdős Problem 1140: do there exist infinitely many `n` such that `n - 2x²` is prime for all `x` with
`2x² < n`?
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Nat.Prime.Defs

@[expose] public section

namespace MathlibExt.NumberTheory.PrimeAfterTwiceSquaresErdosProblem1140Wanted

/-!
Source: T. F. Bloom, Erdős Problems, Problem #1140, https://www.erdosproblems.com/1140 (status
DISPROVED). UnsolvedMath record UM-30007181 (`EP-1140`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.

`x` ranges over the integers `x ≥ 0`, so `n` itself must be prime; this matches the known list `2,
5, 7, 13, 31, 61, 181, 199`, which would contain `4` and `15` if `x = 0` were excluded. Compared
with the formal-conjectures statement `ErdosProblems/1140.lean` (equivalent; no code imported).
-/

/-- `n ≥ 1` and `n - 2x²` is prime for every integer `x ≥ 0` with `2x² < n` (`x = 0` makes `n`
itself prime). -/
def AllTwiceSquareShiftsPrime (n : ℕ) : Prop :=
  0 < n ∧ ∀ x : ℕ, 2 * x ^ 2 < n → (n - 2 * x ^ 2).Prime

/-- Erdős Problem 1140: infinitely many `n` have this property. -/
def infinitelyManyTwiceSquareShiftsPrime : Prop :=
  {n : ℕ | AllTwiceSquareShiftsPrime n}.Infinite

/--
**Finitely many n have n − 2x² prime for all small x.**
It is not the case that there are infinitely many natural numbers $n \ge 1$ such that $n - 2x^2$ is
prime for every integer $x \ge 0$ with $2x^2 < n$.

It asserts the negation of the proposition [Erdős Problem 1140 (integers n with n − 2x² prime for
all small x)](infinitely-many-twice-square-shifts-prim.md).

Sources:
- T. F. Bloom, Erdős Problems, Problem #1140, https://www.erdosproblems.com/1140 (page read 11
  December 2026, in a stored copy of 28 November 2026; records: "The known such $n$ are [...] It is
  known that these are, with at most one exception, all such $n$.").
- M. Epure and A. Gica, Principal quadratic real fields in connection with some additive problems,
  Bull. Math. Soc. Sci. Math. Roumanie (N.S.) (2010), 251–259, Theorem 4.1.
- R. A. Mollin and H. C. Williams, Period four and real quadratic fields of class number one, Proc.
  Japan Acad. Ser. A Math. Sci. (1989), 89–93.
-/
public theorem_wanted infinitelyManyTwiceSquareShiftsPrime_refuted :
    ¬ infinitelyManyTwiceSquareShiftsPrime

end MathlibExt.NumberTheory.PrimeAfterTwiceSquaresErdosProblem1140Wanted

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Ramanujan.ReciprocalPi1103.PolyCert
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Tests for the sparse polynomial certificate utilities -/

namespace MathlibExtTest.Analysis.Ramanujan

open MathlibExt.Analysis.Ramanujan.ReciprocalPi1103

namespace PolyCertTests

open PolyCert

-- `(u + v)(u - v) = u² - v²`, evaluated exactly.
example : evalM (lmul [(1, 1, 0), (1, 0, 1)] [(1, 1, 0), (-1, 0, 1)]) (3 : ℤ) 2 = 5 := by
  decide +kernel

-- Kronecker evaluation of rows agrees with ordinary evaluation.
example : evalRK [(1, [(2, 1), (-1, 0)])] 10 3 = 19000 := by decide +kernel

example : evalRK [(1, [(2, 1), (-1, 0)])] 10 3 = evalM (flat [(1, [(2, 1), (-1, 0)])]) 10 1000 :=
  evalRK_eq _ 10 3

-- `kronecker_zero` turns one integer evaluation into an identity in every commutative ring.
example (u v : ℝ) :
    evalM (lmul [(1, 1, 0), (1, 0, 1)] [(1, 1, 0), (-1, 0, 1)]) u v = u ^ 2 - v ^ 2 := by
  have key := kronecker_zero
    ([(1, 2, 0), (-1, 0, 2)] ++ lneg (lmul [(1, 1, 0), (1, 0, 1)] [(1, 1, 0), (-1, 0, 1)])) 10 3
    (by decide +kernel) (by decide +kernel) (by decide +kernel) u v
  rw [evalM_append, evalM_lneg] at key
  have h : evalM [(1, 2, 0), (-1, 0, 2)] u v = u ^ 2 - v ^ 2 := by simp [evalM]; ring
  linarith

-- Substitute `u+v` and `u-v` into `X²-Y²`. At `(3, 2)` this is `5²-1² = 24`.
example : evalM (lsubst [(1, [2, 0]), (-1, [0, 2])]
    [[(1, 1, 0), (1, 0, 1)], [(1, 1, 0), (-1, 0, 1)]]) (3 : ℤ) 2 = 24 := by decide +kernel

-- A false identity is refuted by the same evaluation.
example : evalM ([(1, 2, 0), (1, 0, 2)] ++ lneg (lmul [(1, 1, 0), (1, 0, 1)]
    [(1, 1, 0), (-1, 0, 1)])) (10 : ℤ) ((10 ^ 3 : ℕ) : ℤ) ≠ 0 := by
  decide +kernel

-- The degree and size side conditions are checked, not assumed.
example : ¬ (l1 [(1, 2, 0), (-1, 0, 2)] < 2) := by decide +kernel
example : ¬ ∀ m ∈ ([(1, 3, 0)] : List Mono), m.2.1 < 3 := by decide +kernel

-- Formal partial derivatives are the real ones.
example : deriv (fun x => evalM [(1, 2, 1)] x (3 : ℝ)) 2 = 12 := by
  rw [deriv_fst]; norm_num [evalM, dU]

example : deriv (fun y => evalM [(1, 2, 1)] (2 : ℝ) y) 5 = 4 := by
  rw [deriv_snd]; norm_num [evalM, dV]

-- Canonical row form: sorted, nonempty rows, distinct exponents, nonzero coefficients.
example : RowsCanonical [(0, [(1, 0), (2, 1)]), (1, [(3, 0)])] := by decide +kernel
example : ¬ RowsCanonical [(0, [(1, 1), (2, 1)])] := by decide +kernel
example : ¬ RowsCanonical [(0, [(0, 1)])] := by decide +kernel
example : ¬ RowsCanonical [(1, [(1, 0)]), (0, [(1, 0)])] := by decide +kernel
example : ¬ RowsCanonical [(0, [])] := by decide +kernel

end PolyCertTests

end MathlibExtTest.Analysis.Ramanujan

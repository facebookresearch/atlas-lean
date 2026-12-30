/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.SatisfiabilityOfQuadraticEquationsOverGFqMemNP
meta import all CSLibExt.Complexity.NPComplete.SatisfiabilityOfQuadraticEquationsOverGFqMemNP

/-! # Certificate checks for SATISFIABILITY OF QUADRATIC EQUATIONS OVER GF[q] -/

namespace MetaMathlibExt.Complexity.NPComplete.SatisfiabilityOfQuadraticEquationsOverGFq

example : quadraticEquationsDec ∈ Cslib.Complexity.NP := quadraticEquations_mem_NP

-- Over `GF[3]`, the polynomials `x₀x₁ + 2` and `x₀ + 2x₁` have the common root `(1, 1)` and differ
-- at the origin, the point of the empty table.
private abbrev P : List Terms := [[(1, [0, 1]), (2, [])], [(1, [0]), (2, [1])]]

private abbrev three : List (ℕ × List ℕ) := [(2, [2])]

#guard verify ((3, 2, P, 2), (three, [[]], [(0, 1), (1, 1)]))

-- At `(1, 2)` neither polynomial vanishes; at `(1, 0)` none does, and at the origin only one does.
#guard !verify ((3, 2, P, 1), (three, [[]], [(0, 1), (1, 2)]))
#guard !verify ((3, 2, P, 1), (three, [[]], [(0, 1)]))
#guard !verify ((3, 2, P, 2), (three, [[]], []))
#guard verify ((3, 2, P, 1), (three, [[]], []))

-- The two polynomials must be shown to differ, here not at their common root.
#guard !verify ((3, 2, P, 2), (three, [], [(0, 1), (1, 1)]))
#guard !verify ((3, 2, P, 2), (three, [[(0, 1), (1, 1)]], [(0, 1), (1, 1)]))

-- The modulus needs its primality certificate, and `K` must be positive.
#guard !verify ((3, 2, P, 2), ([], [[]], [(0, 1), (1, 1)]))
#guard !verify ((3, 2, P, 0), (three, [[]], [(0, 1), (1, 1)]))

-- A coefficient `≥ q`, a square, three variables and an index `≥ n` are not allowed.
#guard !verify ((3, 2, [[(3, [0])]], 1), (three, [], []))
#guard !verify ((3, 2, [[(1, [0, 0])]], 1), (three, [], []))
#guard !verify ((3, 3, [[(1, [0, 1, 2])]], 1), (three, [], []))
#guard !verify ((3, 2, [[(1, [2])]], 1), (three, [], []))

-- The number of variables is written in binary; a table lists only the variables that occur.
#guard verify ((2, 2 ^ 100, [[(1, [2 ^ 99]), (1, [])]], 1), ([], [], [(2 ^ 99, 1)]))

-- `x₀x₁` and `x₁x₀` are one polynomial, so no certificate is accepted.
example (c : Certificate) : verify ((3, 2, [[(1, [0, 1])], [(1, [1, 0])]], 1), c) = false := by
  refine Bool.eq_false_iff.2 fun h => ?_
  have hd := (sound h).1.2.2.1
  simp [poly, term, mul_comm] at hd

end MetaMathlibExt.Complexity.NPComplete.SatisfiabilityOfQuadraticEquationsOverGFq

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.BirkhoffMarkovDegreeAIMComputationProblem16

/-! Tests for the Birkhoff toric ideal on four candidates. -/

namespace MathlibExtTest.Algebra.BirkhoffMarkovDegreeAIMComputationProblem16

open MathlibExt.Algebra.BirkhoffMarkovDegreeAIMComputationProblem16Wanted

example : RingHom.ker (birkhoffToricMap ℚ 4) = Ideal.span (birkhoffBinomials ℚ 4 3) :=
  (birkhoffMarkovDegreeThree_holds ℚ 4 (by decide)).1

example : RingHom.ker (birkhoffToricMap ℚ 4) ≠ Ideal.span (birkhoffBinomials ℚ 4 2) :=
  (birkhoffMarkovDegreeThree_holds ℚ 4 (by decide)).2

end MathlibExtTest.Algebra.BirkhoffMarkovDegreeAIMComputationProblem16

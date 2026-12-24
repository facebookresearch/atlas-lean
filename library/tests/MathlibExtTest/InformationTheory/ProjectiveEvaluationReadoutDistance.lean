/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ProjectiveEvaluationReadoutDistance
import Mathlib.Tactic

/-! # Projective readouts of reduced polynomial pairs

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.3, Construction 5.14 and Proposition 5.15, pp. 139–140; §5.1, Proposition 5.5(1), p. 134.
Vadhan evaluates polynomial messages and bounds agreements by roots; Proposition 5.5(1) and its
proof give the corrupted-report criterion. The projective columns and pole handling are proved
here. -/

open MathlibExt.InformationTheory.ProjectiveEvaluationReadoutDistance
open Polynomial
namespace ProjectiveEvaluationReadoutDistanceTest
-- At zero the column for 1/X still agrees with the nonzero reported pole.
example : agrees (1 : ℚ[X]) Polynomial.X (3,0) 0 := by simp [agrees]
end ProjectiveEvaluationReadoutDistanceTest

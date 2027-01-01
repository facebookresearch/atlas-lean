/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.UnorientedTripleWalkComponents
import Mathlib.Tactic

/-! # Component reversal ambiguity of unoriented walk triples

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, transitions and powers of a finite walk, pp. 35–37. Vadhan describes finite random walks
and their transition matrices. The result describes the componentwise ambiguity of the
unoriented stationary triple readout. -/

open MathlibExt.Probability.UnorientedTripleWalkComponents
namespace UnorientedTripleWalkComponentsTest
-- Reversing both edges exchanges the two summands.
example (p : Bool → ℝ) (F : Bool → Bool → ℝ) (i j k : Bool) :
    triple p F i j k = triple p F k j i := by simp [triple,add_comm]
end UnorientedTripleWalkComponentsTest

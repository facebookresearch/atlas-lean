/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.NeighborProductPolynomialReadouts
import Mathlib.Tactic

/-! # Adjacent-product evaluation codes up to sign

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.1, univariate root bound, pp. 13–14; §5.1.3, Construction 5.14 and Proposition 5.15, pp. 139–140. Vadhan bounds agreements of polynomial evaluation words. The neighboring-product observation and its sign ambiguity are proved here. -/

open MathlibExt.InformationTheory.NeighborProductPolynomialReadouts
namespace NeighborProductPolynomialReadoutsTest
-- The readout of X at the origin vanishes even for a nonzero shift.
example : (scan (3:ℚ) Polynomial.X).eval 0=0 := by simp [scan]
end NeighborProductPolynomialReadoutsTest

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.NeighborRatioPolynomialRigidity
import Mathlib.Tactic

/-! # Rigidity of ratios of neighboring polynomial evaluations

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Construction 5.14 and Proposition 5.15, pp. 139–140. Vadhan uses polynomial evaluation words over finite fields. The neighboring cross-determinant criterion is derived here in characteristic zero. -/

namespace NeighborRatioPolynomialRigidityTest
open MathlibExt.InformationTheory.NeighborRatioPolynomialRigidity
example : (cross (1:ℚ) Polynomial.X (Polynomial.X+1)).eval 2= -1 := by
  norm_num [cross,Polynomial.taylor_eval]
end NeighborRatioPolynomialRigidityTest

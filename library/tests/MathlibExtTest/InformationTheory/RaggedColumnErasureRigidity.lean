/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.RaggedColumnErasureRigidity
import Mathlib.Tactic

/-! # Root alignment at the designed weight of a ragged evaluation code

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, *Foundations and Trends in Theoretical Computer Science*, Vol. 7, Nos. 1–3 (2011), §5.1, Construction 5.14, p. 139. Vadhan describes univariate Reed–Solomon evaluation. The unequal column domains and the extremal alignment requirement are local. -/

namespace RaggedColumnErasureRigidityTest
open MathlibExt.InformationTheory.RaggedColumnErasureRigidity Polynomial

example : hits ({1,2,3} : Finset ℚ) (X - C 3) + hits ({3,4} : Finset ℚ) (X - C 3) = 3 := by
  norm_num [hits, Finset.filter_insert, Finset.filter_singleton, sub_eq_zero]

end RaggedColumnErasureRigidityTest

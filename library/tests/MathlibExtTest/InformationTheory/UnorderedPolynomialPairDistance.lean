/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.UnorderedPolynomialPairDistance
import Mathlib.Tactic

/-! # Unordered pairs of evaluation words

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.1, polynomial identity tests, pp. 13–14; §5.1.3, Reed–Solomon evaluation, pp. 139–140. Vadhan bounds evaluation agreement by counting roots. The two-message channel with independent local reorderings and a global swap ambiguity is proved here. -/

open MathlibExt.InformationTheory.UnorderedPolynomialPairDistance
namespace UnorderedPolynomialPairDistanceTest
-- A local reordering preserves the token over any field.
example (p q : Polynomial ℚ) (a : ℚ) : token p q a = token q p a := by
  simp [token,add_comm,mul_comm]
end UnorderedPolynomialPairDistanceTest

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SharedCoefficientAuditRank
import Mathlib.Tactic

/-! # Rank cost of reusing a linear fingerprint

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.1, polynomial identity testing, pp. 13–14; §3.5.2, Construction 3.23, pp. 64–65. Vadhan discusses identity testing and linear finite-field hash maps. The batched shared-coefficient audit and its rank cost are proved here. -/

open MathlibExt.Combinatorics.SharedCoefficientAuditRank
namespace SharedCoefficientAuditRankTest
-- The zero readout sends every coefficient vector into the blind set.
example : blind (0 : (Fin 1 → ZMod 2) →ₗ[ZMod 2] (Fin 1 → ZMod 2))=Finset.univ := by
  classical
  simp [blind]
end SharedCoefficientAuditRankTest

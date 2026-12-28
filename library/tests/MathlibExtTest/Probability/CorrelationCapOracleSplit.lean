/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.CorrelationCapOracleSplit
import Mathlib.Tactic

/-! # Correlated oracle-error effort allocation

Vadhan estimates an oracle expectation. The two independently budgeted channels here may have
correlated errors with an unknown correlation up to a cap.

Source: [Salil P. Vadhan, *Pseudorandomness* (§2.3.1, Computational Problem 2.23, p.
24)][vadhan2012pseudorandomness]. -/

namespace CorrelationCapOracleSplitTest
open MathlibExt.Probability.CorrelationCapOracleSplit

example : risk 4 1 0 2 = 25 ∧ risk 4 1 1 2 = 45 := by norm_num [risk]

end CorrelationCapOracleSplitTest

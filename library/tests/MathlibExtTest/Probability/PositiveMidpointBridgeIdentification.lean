/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.PositiveMidpointBridgeIdentification
import Mathlib.Tactic

/-! # Identification by two-step midpoint bridges

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, finite walk transition matrices and powers, pp. 35–37. Vadhan describes finite walk transition matrices. The inverse result from midpoint laws of positive kernels is proved here. -/

open MathlibExt.Probability.PositiveMidpointBridgeIdentification
namespace PositiveMidpointBridgeIdentificationTest
-- A uniform two-state transition leaves either midpoint equally likely.
example : bridge (fun _ _ : Bool ↦ 1/2) true false true=1/2 := by
  norm_num [bridge,Fintype.sum_bool]
end PositiveMidpointBridgeIdentificationTest

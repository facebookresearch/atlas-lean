/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ReflectedLagHiddenLapLength
import Mathlib.Tactic

/-! # Identifying a ring from reflected lag readings

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, p. 36. Vadhan discusses following a walk around a graph. Here an edge-to-edge signal adds the surviving contributions of two opposite routes; the ring length is not reported. -/

namespace ReflectedLagHiddenLapLengthTest
open MathlibExt.Probability.ReflectedLagHiddenLapLength

example : (panel 0 (1/2) 16 0).1 = 17 ∧ (panel 0 (1/2) 16 0).2.2.1 = 8 := by
  norm_num [panel]

end ReflectedLagHiddenLapLengthTest

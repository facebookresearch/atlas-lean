/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.PersistentModeCubicBridgeSigns
import Mathlib.Tactic

/-! # Couplings that orient an anonymous persistent walk mode

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, walk operators, pp. 36–37. Vadhan uses powers of transition operators to study walks. The unknown persistent choice and its orientation through the third lag are derived here. -/

namespace PersistentModeCubicBridgeSignsTest
open MathlibExt.Probability.PersistentModeCubicBridgeSigns Matrix

example (A D : Matrix (Fin 2) (Fin 2) ℝ) : pooled A D 3 = pooled A (-D) 3 := by
  simp [pooled,sub_eq_add_neg,add_comm]

end PersistentModeCubicBridgeSignsTest

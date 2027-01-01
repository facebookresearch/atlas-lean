/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.CriticalVetoMenuShadow
import Mathlib.Tactic

/-! # Veto threshold for a hidden sampling menu

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.4, Definition 3.29, p. 71. Vadhan samples a sequence of addresses using a seed. Here each seed selects a menu, a slot may disappear, and the decoder observes only the named output masses. -/

namespace CriticalVetoMenuShadowTest
open MathlibExt.Probability.CriticalVetoMenuShadow

example : named ({true,false} : Finset Bool) {false} true=1 ∧
    named ({true,false} : Finset Bool) {false} false=0 := by norm_num [named]

end CriticalVetoMenuShadowTest

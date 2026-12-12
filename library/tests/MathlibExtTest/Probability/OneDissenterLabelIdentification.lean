/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.OneDissenterLabelIdentification
import Mathlib.Tactic

/-! # Source identification from near-unanimous panels

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.2.3, independent repetition, pp. 22–23; §6.1.2, finite sources, pp. 171–173. Vadhan uses independent repetitions and finite source masses. This one-dissenter protocol and its identifiability theorem are proved here. -/

open MathlibExt.Probability.OneDissenterLabelIdentification
namespace OneDissenterLabelIdentificationTest
example : mass 0 (1/2)=3/8 := by norm_num [mass]
end OneDissenterLabelIdentificationTest

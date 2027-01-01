/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.RotatedAlphabetPrivateReplacement
import Mathlib.Tactic

/-! # Common symbol rotations and private replacements

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Definition 5.2, p. 133. Vadhan defines relative distance using coordinate disagreement. This latent common rotation and independent replacement observation model is derived here. -/

namespace RotatedAlphabetPrivateReplacementTest
open MathlibExt.InformationTheory.RotatedAlphabetPrivateReplacement

example : agree (1/3) (1/2) (3/4) true false=5/24 := by norm_num [agree]

end RotatedAlphabetPrivateReplacementTest

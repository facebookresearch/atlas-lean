/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.RainbowColumnRadiusCredit
import Mathlib.Tactic

/-! # Radius credits for rainbow columns

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, *Foundations and Trends in Theoretical Computer Science*, Vol. 7, Nos. 1–3 (2011), §5.1.1, Definition 5.2, p. 133. Vadhan defines symbolwise Hamming distance. The additional-budget question for one common received word is proved here. -/

namespace RainbowColumnRadiusCreditTest
open MathlibExt.InformationTheory.RainbowColumnRadiusCredit

example : toll (0 : Fin 3) 1 2 = 2 ∧ toll (0 : Fin 3) 1 0 = 1 := by decide

end RainbowColumnRadiusCreditTest

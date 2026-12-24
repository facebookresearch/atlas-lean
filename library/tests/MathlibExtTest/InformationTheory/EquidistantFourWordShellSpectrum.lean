/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.EquidistantFourWordShellSpectrum
import Mathlib.Tactic

/-! # Simultaneous exact Hamming shells for four binary words

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Definition 5.2, p. 133. Vadhan defines relative Hamming distance as a fraction. The exact integer shell spectrum for a common received word is proved here. -/

namespace EquidistantFourWordShellSpectrumTest
open MathlibExt.InformationTheory.EquidistantFourWordShellSpectrum

example : ¬ shell 1 0 2 ∧ shell 1 1 3 ∧ shell 1 1 4 := by
  simp only [MathlibExt.InformationTheory.EquidistantFourWordShellSpectrum.spectrum]
  norm_num; omega

end EquidistantFourWordShellSpectrumTest

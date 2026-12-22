/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.BlockShuffleHammingSpectrum
import Mathlib.Tactic

/-! # Hamming spectra under within-block shuffling

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, words and relative Hamming distance, pp. 132–134. Vadhan compares words by coordinate disagreements. The block-histogram-preserving spectrum uses unnormalized integer distances and is proved here. -/

namespace BlockShuffleHammingSpectrumTest
open MathlibExt.InformationTheory.BlockShuffleHammingSpectrum
example : mismatch ({0,1} : Finset ℕ) {1,2} = 2 := by decide
end BlockShuffleHammingSpectrumTest

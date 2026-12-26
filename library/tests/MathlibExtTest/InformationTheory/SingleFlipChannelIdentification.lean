/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.SingleFlipChannelIdentification
import Mathlib.Tactic

/-! # Identifiability after one unlocated bit flip

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.5, Problem 5.3(1), p. 160; §5.1.1, Definition 5.2, p. 133. Vadhan asks about decoding under a different bit-flip model. The diagonalization by characters is the Cayley-graph remark of §8.2, p. 306. The exactly-one-flip operator and the identification result are derived here. -/

open MathlibExt.InformationTheory.SingleFlipChannelIdentification
namespace SingleFlipChannelIdentificationTest
-- In two dimensions the character of one coordinate is entirely erased.
example : readout (BooleanCube.cubeChi 2 ({0} : Finset (Fin 2)))=(fun _ ↦ 0) := by
  have h := observable (fun _ : BooleanCube.BoolCube 2 ↦ 0) (fun _ ↦ 0)
  exact (h.2.2.2 {0} (by decide +kernel)).1
end SingleFlipChannelIdentificationTest

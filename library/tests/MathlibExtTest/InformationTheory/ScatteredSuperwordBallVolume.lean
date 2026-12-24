/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ScatteredSuperwordBallVolume
import Mathlib.Tactic

/-! # Volume of an insertion-only word ball

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1.1, Definitions 5.2–5.4, pp. 133–134. Vadhan defines fixed-length substitution balls. Here insertions can shift coordinates and embeddings are not counted more than once; the distinct superword volume is derived here. -/

open MathlibExt.InformationTheory.ScatteredSuperwordBallVolume
namespace ScatteredSuperwordBallVolumeTest
-- Four of the eight binary triples fail to contain 00. The trace 01 has the same
-- complement volume although duplicated letters give different embedding multiplicities.
example : missed [false,false] 3 = 4 ∧ missed [false,true] 3 = 4 := by decide +kernel
end ScatteredSuperwordBallVolumeTest

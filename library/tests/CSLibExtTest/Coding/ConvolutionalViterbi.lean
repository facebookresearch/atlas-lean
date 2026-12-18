/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Coding.ConvolutionalViterbi

open Cslib.CodingTheory.Convolutional

-- Emit the raw input twice and its XOR with the preceding input once.
private def taps : Taps 1 3 where
  feedback := 0
  output j := if j = 2 then 1 else 0
  pushed := fun _ ↦ false
  direct := fun _ ↦ true

-- The sent blocks are 111, 001. Flip just the first transmitted bit.
example : viterbi taps [![false, true, true], ![false, false, true]] = [true, false] := by
  decide +kernel

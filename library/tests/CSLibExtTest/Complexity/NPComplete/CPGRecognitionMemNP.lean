/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.CPGRecognitionMemNP

/-! # The recognition language and malformed inputs -/

open MetaMathlibExt BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.CPGRecognition

example : cpgRecognitionDec ∈ Cslib.Complexity.NP := cpgRecognition_mem_NP

example (x : List Bool) (h : bitDecode (α := CPGRecognitionInstance) x = none) :
    cpgRecognitionDec x = false := by simp [cpgRecognitionDec, h]

example (n : ℕ) : cpgRecognitionDec (bitEncode ((n, []) : CPGRecognitionInstance)) = true := by
  have ha : Certificate.Accept (n, []) (0, []) := by
    simp [Certificate.Accept, Certificate.Good, Certificate.labels, WellFormed]
  simp only [cpgRecognitionDec, bitDecode_bitEncode, decide_eq_true_iff]
  exact Certificate.sound ha

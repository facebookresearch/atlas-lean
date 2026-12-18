/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Quantum.ConditionalHadamardFibers

/-! # Two observed labels with the same final masses but a different relative phase -/

namespace CSLibExtTest.SimonFiber

open Cslib.SimonFiber Cslib.BernsteinVazirani Matrix

private abbrev Word := Fin 2 → ZMod 2
private def a : Word := ![0,1]
private def e : Word := ![1,0]
private def label (w : Word) := w 0
private theorem promise : ∀ z x, label z = label x ↔ z = x ∨ z = x + a := by decide
private theorem nonzero : a ≠ 0 := by decide

private noncomputable def amplitude (x y : Word) :=
  (hadamard 2 *ᵥ (fun z => labelBranch label (label x) z /
    (Real.sqrt (2 / (2 : ℝ)^2) : ℂ))) y

private theorem value (x y : Word) : amplitude x y =
    if bitDot y a = 0 then (Real.sqrt 2 : ℂ) * hadamardScale 2 * signOfBit (bitDot y x) else 0 :=
  hadamard_label_amplitude label nonzero promise x y

-- Both branches agree at zero frequency. At frequency e their signs are opposite, so the
-- two states differ by more than a common sign although the measurement laws agree.
example : amplitude 0 0 = amplitude e 0 ∧ amplitude 0 e = -amplitude e e ∧
    amplitude 0 e ≠ 0 := by
  have h₁ : bitDot e e = 1 := by decide
  have h₂ : bitDot e a = 0 := by decide
  simp only [value, h₁, h₂, bitDot_zero_left, bitDot_zero_right, signOfBit_zero, signOfBit_one,
    ite_true, mul_one, mul_neg_one, neg_neg, true_and]
  simp [hadamardScale]

-- Checking destructive interference at a forbidden frequency does not require deciding a
-- matrix norm numerically.
example (x : Word) : amplitude x a = 0 := by
  have h : bitDot a a = 1 := by decide
  simp [value, h]

end CSLibExtTest.SimonFiber

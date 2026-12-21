/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PiTranscendence

/-! # Tests for transcendence of π -/

example : Transcendental ℚ Real.pi := transcendental_pi

example : Polynomial.aeval Real.pi (Polynomial.X - Polynomial.C (3 : ℚ)) ≠ 0 :=
  fun h ↦ Polynomial.X_sub_C_ne_zero 3 (transcendental_iff.mp transcendental_pi _ h)

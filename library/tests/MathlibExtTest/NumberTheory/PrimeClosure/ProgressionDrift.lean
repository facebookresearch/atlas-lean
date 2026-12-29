/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimeClosure.ProgressionDrift
import Mathlib.Tactic

open Finset MathlibExt.NumberTheory.PrimeClosure

example (A B m : ℕ) [NeZero m] (h : A ≤ B) (r : ZMod m) :
    |(((Ico A B).filter fun x : ℕ => (x : ZMod m) = r).card : ℝ) -
      ((B - A : ℕ) : ℝ) / m| ≤ m * 2 := by
  have hd := progression_drift A B h r 0
  simpa [Nat.card_Ico, ← Complex.ofReal_natCast, ← Complex.ofReal_div,
    ← Complex.ofReal_sub, Real.norm_eq_abs] using hd

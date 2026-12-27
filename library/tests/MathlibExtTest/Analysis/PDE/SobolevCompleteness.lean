/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.PDE.SobolevCompleteness

/-! # Endpoint and definiteness checks for the Sobolev norm -/

open MeasureTheory Set
open scoped ENNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.CylinderSobolev
open WantedExt.Analysis.SobolevCompletenessWanted

example (k : ℕ) (U : Set (E 0)) : sobolevNormDisplayed k ⊤ U 0 = 0 := by
  simp [sobolevNormDisplayed, weakDerivNorm_zero]

example {n k : ℕ} {U : Set (E n)} (hU : IsOpen U) {u : E n → ℝ}
    (hu : MemSobolevOn k 2 U u) (G : (Fin n → ℕ) → E n → ℝ)
    (hG : ∀ a ∈ multiIndices n k, MemLp (G a) 2 (volume.restrict U) ∧ IsWeakDerivOn U a u (G a))
    (h : sobolevInnerSum k U G G = 0) : u =ᵐ[volume.restrict U] 0 :=
  ((sobolev_complete hU 2 one_le_two).2.1 rfl).2.2.1 u hu G hG h

-- The `p = 2` Hilbert norm identity from `sobolev_complete`.
example {n k : ℕ} {U : Set (E n)} (hU : IsOpen U) {u : E n → ℝ}
    (hu : MemSobolevOn k 2 U u) (G : (Fin n → ℕ) → E n → ℝ)
    (hG : ∀ a ∈ multiIndices n k, MemLp (G a) 2 (volume.restrict U) ∧ IsWeakDerivOn U a u (G a)) :
    ENNReal.ofReal (sobolevInnerSum k U G G) = sobolevNormDisplayed k 2 U u ^ (2 : ℝ) :=
  (((sobolev_complete hU 2 one_le_two).2.1 rfl).2.1 u hu G hG).1

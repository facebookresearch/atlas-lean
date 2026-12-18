/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Calculus.DerivativeSqueeze
import Mathlib.Analysis.Calculus.Deriv.Pow

open RealAnalysis Set

-- One-sided differentiation of a product needs no regularity of its bounded factor.
example {f : ℝ → ℝ} (hf : ∀ x ∈ Ici 0, |f x| ≤ 1) :
    HasDerivWithinAt (fun x => f x * x ^ 2) 0 (Ici 0) 0 := by
  apply hasDerivWithinAt_zero_mul_of_bounded (g := fun x => x ^ 2) hf (by simp)
  simpa using (hasDerivAt_pow 2 (0 : ℝ)).hasDerivWithinAt (s := Ici 0)

-- The squeeze statement applies even when the bounds coincide everywhere.
example {f : ℝ → ℝ} {S : Set ℝ} {c D : ℝ} (h : HasDerivWithinAt f D S c) :
    HasDerivWithinAt f D S c :=
  hasDerivWithinAt_of_sandwich (fun _ _ => le_rfl) (fun _ _ => le_rfl) rfl rfl h h

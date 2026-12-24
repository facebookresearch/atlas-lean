/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.GaussianMixtureRatioOrder
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MathlibExt.Probability Finset
open scoped BigOperators

open Real

example {n : ℕ} [NeZero n] (u q r : Fin n → ℝ) (hu : StrictMono u) (hq : ∀ i, 0 < q i)
    (hr : ∀ i, 0 < r i) (mono : Monotone r) (v : ℝ) (hv : 0 < v) (x y : ℝ) (xy : x<y) :
    let L := fun z => (∑ i,q i*r i*exp (-(z-u i)^2/(2*v)))/(∑ i,q i*exp (-(z-u i)^2/(2*v)))
    L x=L y → ∀ i j, r i=r j := by
  intro L eq i j
  have no := (gaussian_mixture_ratio_order u q r hu hq hr mono v hv).2.2 x y xy |>.2.mpr
  have stop : ¬∃ i j,i<j ∧ r i<r j := fun e => (ne_of_lt (no e)) eq
  rcases lt_trichotomy i j with e|e|e
  · exact le_antisymm (mono e.le) (le_of_not_gt fun gt => stop ⟨i,j,e,gt⟩)
  · rw [e]
  · exact (le_antisymm (mono e.le) (le_of_not_gt fun gt => stop ⟨j,i,e,gt⟩)).symm

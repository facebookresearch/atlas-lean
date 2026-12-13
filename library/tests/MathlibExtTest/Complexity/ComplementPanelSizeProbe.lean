/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ComplementPanelSizeProbe
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- Four independent coins have alternating odds 1 and 3. The eligible bank
-- could be the first two or all four. Compute the (unnormalized) whole-count
-- transforms rather than inferring multiplicity from a population variance.
example (z : ℝ) :
    let f := fun a t : ℝ => 1+a*t; let h := fun a t : ℝ => a+t
    let one2 := fun t => (h 1 t*f 3 t+f 1 t*h 3 t)*f 1 t*f 3 t/2
    let one4 := fun t => (2*h 1 t*f 1 t*(f 3 t)^2+2*h 3 t*f 3 t*(f 1 t)^2)/4
    let two2 := fun t => h 1 t*h 3 t*f 1 t*f 3 t
    let two4 := fun t => ((h 1 t)^2*(f 3 t)^2+(h 3 t)^2*(f 1 t)^2+
      4*h 1 t*h 3 t*f 1 t*f 3 t)/6
    one2 z=one4 z ∧ two2 2≠two4 2 := by
  dsimp; exact ⟨by ring,by norm_num⟩

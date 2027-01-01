/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SixBatchSpanHeterogeneity
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- A cut lies between the batch extrema unless all observations are on the
-- same side. For x ≥ 0, l > 0 and 0 < w < 1, y is the outward tail probability
-- on the chosen side. The third
-- reading adds no information to the second. The fourth and sixth keep
-- distinct shape information.
example (x l w : ℝ) :
    let y := w*Real.exp (-x/l)
    let cut := fun n : ℕ => 1-y^n-(1-y)^n
    cut 2=2*y-2*y^2 ∧ cut 3=(3/2)*cut 2 ∧ cut 4=4*y-6*y^2+4*y^3-2*y^4 ∧
      cut 6=6*y-15*y^2+20*y^3-15*y^4+6*y^5-2*y^6 := by
  intro y cut; dsimp only [cut]; exact ⟨by ring,by ring,by ring,by ring⟩

-- With all pair-span means normalized to one, mix two different shapes so
-- their fourth-span average exactly matches an interior shape. The sixth
-- span still separates them. The mixing weight is strictly interior.
example :
    let X := fun t : ℚ => t^2/(1-t)
    let G := fun t => 137/60+43/60*X t-t*X t/15
    let l : ℚ := (1/4)*(3/4); let h : ℚ := 1/4; let m : ℚ := (1/3)*(2/3)
    let p := (X h-X m)/(X h-X l)
    0<p ∧ p<1 ∧ p*X l+(1-p)*X h=X m ∧ p*G l+(1-p)*G h<G m := by
  norm_num

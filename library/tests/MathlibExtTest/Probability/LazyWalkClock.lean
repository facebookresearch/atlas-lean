/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.Probability.LazyWalkClock

open ProbabilityTheory.LazyClock

private def spike (i k : ℕ) : ℚ := if k = i then 1 else 0
#guard clock 4 (spike 2) = 3 / 8
#guard clock 5 (spike 2) = 5 / 16
#guard clock 0 (spike 1) = 0

-- Real moves on the three-cycle may advance by either one or two. Both real ports move.
private def cycleStep (v : Fin 3) (p : Bool) := v + (if p then 2 else 1)
private def atZero (v : Fin 3) : ℚ := if v = 0 then 1 else 0
#guard endpoint cycleStep 0 atZero 0 = 1
#guard endpoint cycleStep 1 atZero 0 = 1 / 2
#guard endpoint cycleStep 2 atZero 0 = 3 / 8
#guard endpoint cycleStep 3 atZero 0 = 11 / 32
#guard endpoint cycleStep 2 atZero 1 = 5 / 16

-- Independent enumeration of all 64 three-step hold/port seeds.
private def execute (hold port : Fin 3 → Bool) :=
  (List.finRange 3).foldl (fun v i ↦ if hold i then v else cycleStep v (port i)) (0 : Fin 3)
#guard ((Finset.univ : Finset ((Fin 3 → Bool) × (Fin 3 → Bool))).filter
  (fun z ↦ execute z.1 z.2 = 0)).card = 22

example (t k : ℕ) :
    |endpoint cycleStep (t+k) (fun v ↦ if v = 0 then (1 : ℝ) else 0) 0 -
      endpoint cycleStep t (fun v ↦ if v = 0 then (1 : ℝ) else 0) 0| ≤ k / Real.sqrt (t+1) := by
  apply endpoint_shift; intro v; split <;> constructor <;> norm_num

example (f g : Fin 3 → ℝ) (hf : ∀ a, f a ∈ Set.Icc 0 1) (hg : ∀ a, g a ∈ Set.Icc 0 1)
    (hv : 1 / 2 ≤ endpoint cycleStep 64 f 0) (hw : 1 / 2 ≤ endpoint cycleStep 64 g 1) :
    1 / 8 ≤ endpoint cycleStep 65 f 0 * endpoint cycleStep 63 g 1 := by
  have h := shifted_pair cycleStep 0 1 f g hf hg (t := 64) (k := 1) (W := 2)
    (by decide) (by decide) hv hw (by norm_num [Real.sqrt_eq_iff_mul_self_eq])
  norm_num at h ⊢; exact h

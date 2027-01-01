/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.LocalMergeOrientation
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example :
    let x := fun i : ℕ => if i=0 then (0:ℝ) else if i=3 then 2 else 1
    let y := fun i : ℕ => if i=0 ∨ i=3 then (0:ℝ) else 1
    let D := fun (f : ℕ → ℝ) i => f (i+1)-f i
    let P := fun f i => (D f i)^2
    let T := fun f i => P f i+P f (i+1)+(f (i+2)-f i)^2
    ((∀ i≤2,P x i=P y i) ∧ ∀ i<2,T x i=T y i) ∧
      ¬∃ c s : ℝ,∀ i≤3,y i=c+s*x i := by
  intro x y D P T
  refine ⟨?_,?_⟩
  · have eq := (local_merge_orientation 2 (fun _ => 1) x y (by intro _ _; norm_num)).1.mpr
      ⟨by intro i hi; interval_cases i <;> norm_num [x,y],by intro i hi; interval_cases i <;> norm_num [x,y]⟩
    simpa only [one_mul] using eq
  · rintro ⟨c,s,h⟩; have a := h 0 (by decide); have b := h 1 (by decide); have d := h 3 (by decide)
    norm_num [x,y] at a b d; linarith only [a,b,d]

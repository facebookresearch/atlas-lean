/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.OddWalkCalibrationRadius
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- A path feeds a terminal self-loop. Even with the loop and all edge
-- products seen, each extra edge increases the worst admissible root
-- displacement by its full individual error allowance, not half of it.
example (w : ℕ → ℝ) (pos : ∀ j,0≤w j) (r : ℝ) (pr : 0≤r) :
    let B := fun n => r/2+∑ j∈range n,w j
    ∀ n : ℕ,IsGreatest {x : ℝ | ∃ f : ℕ → ℝ, |2*f 0|≤r ∧
      (∀ j<n,|f j+f (j+1)|≤w j) ∧ x=|f n|} (B n) := by
  intro B n; have size j : 0≤B j := add_nonneg (by positivity) (sum_nonneg fun i _ => pos i)
  have step j : B (j+1)=B j+w j := by dsimp [B]; rw [sum_range_succ]; ring
  constructor
  · refine ⟨fun j => (-1:ℝ)^j*B j,?_,?_,?_⟩
    · simp [B,abs_of_nonneg (show 0≤r/2 by positivity)]; linarith
    · intro j _; dsimp only; rw [pow_succ,step]
      rw [show (-1:ℝ)^j*B j+(-1)^j*(-1)*(B j+w j) = -((-1)^j*w j) by ring]
      simp [abs_mul,abs_pow,abs_of_nonneg (pos j)]
    · simp [abs_mul,abs_pow,abs_of_nonneg (size n)]
  · rintro x ⟨f,h,g,rfl⟩
    have b j (le : j≤n) : |f j|≤B j := by
      induction j with
      | zero => rw [abs_mul] at h; norm_num at h; simpa [B] using (show |f 0|≤r/2 by linarith)
      | succ j ih =>
        have prev := ih (by omega); have edge := g j (by omega)
        have minor := abs_sub (f j+f (j+1)) (f j)
        rw [show f j+f (j+1)-f j=f (j+1) by ring] at minor; rw [step]
        linarith only [minor,prev,edge]
    exact b n le_rfl

-- A two-sign edge sees the product, not the individual signs. For a,b,c,d≤0 these
-- are independent sign probabilities; the algebraic identity holds for arbitrary
-- reals. Expanding the four cells checks the meaning of the constraint in log units.
open Real in
example (a b c d : ℝ) :
    let pos := fun u : ℝ => (1+exp u)/2
    let parity := fun u v => pos u*pos v+(1-pos u)*(1-pos v)
    log ((2*parity a b-1)/(2*parity c d-1))=a+b-(c+d) := by
  intro pos parity; have id u v : 2*parity u v-1=exp (u+v) := by
    dsimp only [pos,parity]; rw [exp_add]; ring
  rw [id,id,←exp_sub,log_exp]

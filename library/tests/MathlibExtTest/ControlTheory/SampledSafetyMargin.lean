/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.ControlTheory.IntersampleEnclosure
import MathlibExt.ControlTheory.SampledSafetyMargin
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open ControlTheory

-- The estimate 10 has error 1 at t = 3. At rate 2 the actual margin lasts through
-- t = 7, where it is 1; one time unit later it is already -1.
example :
    (∀ t ∈ Set.Icc (3 : ℝ) 7, 0 < 9 - 2 * (t - 3)) ∧
      (9 : ℝ) - 2 * (7 - 3) = 1 ∧ (9 : ℝ) - 2 * (8 - 3) = -1 := by
  refine ⟨?_, by norm_num, by norm_num⟩
  intro t ht
  linarith [ht.2]

-- Lowering the strict threshold 9, or admitting equality at 9, would let in
-- this trajectory. Its error saturates the bound even beyond the window.
example :
    (∀ t : ℝ, 3 ≤ t → |(14 - 2 * t) - 9| = 1 + 2 * (t - 3)) ∧
      (14 : ℝ) - 2 * 3 = 8 ∧ (14 : ℝ) - 2 * 7 = 0 := by
  refine ⟨?_, by norm_num, by norm_num⟩
  intro t ht
  rw [abs_of_nonpos (by linarith)]
  ring

-- Zero latency: the only time in the window is the sample. With error 1 the
-- constant margin 0 is admissible at estimate 1, whereas margin 1 is safe at
-- estimate 2. A nonzero drift bound does not change the threshold here.
example :
    Set.Icc (3 : ℝ) (3 + 0) = {3} ∧
      (∀ t : ℝ, 3 ≤ t → |(0 : ℝ) - 1| ≤ 1 + 2 * (t - 3)) ∧
      (∀ t : ℝ, 3 ≤ t → |(1 : ℝ) - 2| ≤ 1 + 2 * (t - 3)) ∧
      ¬ (0 : ℝ) < 0 ∧ 0 < (1 : ℝ) := by
  refine ⟨by simp, ?_, ?_, by norm_num, by norm_num⟩
  · intro t ht
    rw [show |(0 : ℝ) - 1| = 1 by norm_num]
    linarith
  · intro t ht
    rw [show |(1 : ℝ) - 2| = 1 by norm_num]
    linarith

-- Zero drift allows nonconstant margins: the error from estimate 2 is one
-- on either side of t = 4. The margin remains positive on the closed window.
example :
    (∀ t : ℝ, 3 ≤ t → |(if t < 4 then 3 else 1) - (2 : ℝ)| ≤ 1 + 0 * (t - 3)) ∧
      ∀ t ∈ Set.Icc (3 : ℝ) 7, 0 < (if t < 4 then 3 else 1 : ℝ) := by
  constructor
  · intro t _
    by_cases ht : t < 4 <;> norm_num [ht]
  · intro t _
    by_cases ht : t < 4 <;> norm_num [ht]

-- A client constructs the pointwise error bound from a derivative bound and
-- the separate sample error, then certifies a margin on a non-real state type.
example : ∀ t ∈ Set.Icc (3 : ℝ) 7, 0 < 9 - 2 * (t - 3) := by
  let γ : ℝ → ℝ := fun t ↦ 9 - 2 * (t - 3)
  have hderiv (s : ℝ) : HasDerivAt γ (-2) s := by
    simpa [γ] using (((hasDerivAt_id s).sub_const 3).const_mul 2).const_sub 9
  have hmotion (s : ℝ) (hs : 3 ≤ s) : ‖γ s - γ 3‖ ≤ 2 * (s - 3) := by
    have h := (convex_Ici (3 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (C := 2) (f' := fun _ ↦ (-2 : ℝ)) (fun y _ ↦ (hderiv y).hasDerivWithinAt)
      (fun _ _ ↦ by norm_num [Real.norm_eq_abs]) (show (3 : ℝ) ∈ Set.Ici 3 from le_rfl) hs
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hs)] using h
  have herr (t : ℝ) (ht : 3 ≤ t) : |γ t - 10| ≤ 1 + 2 * (t - 3) := by
    rw [← Real.norm_eq_abs]
    exact intersample_displacement_le (γ := γ) (xhat := 10) (ts := 3) (h := t - 3)
      (vbar := 2) (ε := 1) (by norm_num) (fun s hs ↦ hmotion s hs.1)
      (by norm_num [γ, Real.norm_eq_abs]) t ⟨ht, by linarith⟩
  intro t ht
  exact (sampled_safety_margin_latency (X := ℝ × Bool) (ts := 3) (ε := 1) (v := 2) (τ := 4)
    (by norm_num) (by norm_num) (by norm_num)).1 (fun s ↦ (γ s, true)) Prod.fst 10 herr
      (by norm_num) t ⟨ht.1, by linarith [ht.2]⟩

-- A client of the sharpness half obtains equality at each forward time,
-- not just a nonpositive final value. At t = 8 the error budget is 11.
example : ∃ margin : ℝ → ℝ, |margin 8 - 9| = 11 ∧ margin 7 = 0 := by
  obtain ⟨margin, herr, hend⟩ :=
    (sampled_safety_margin_latency (X := ℝ) (ts := 3) (ε := 1) (v := 2) (τ := 4)
      (by norm_num) (by norm_num) (by norm_num)).2
  have herr8 := herr 8 (by norm_num)
  norm_num at herr8 hend
  exact ⟨margin, herr8, hend⟩

#print axioms sampled_safety_margin_latency

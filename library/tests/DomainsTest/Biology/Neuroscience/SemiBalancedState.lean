/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Neuroscience.SemiBalancedState

/-!
# Checks for semi-balance

A recurrent network can have both active and silent populations. A one-population network
with no recurrence tests the two saturation regimes and the strict saturation bound.
-/

open Filter Matrix Topology Domains.Biology.Neuroscience

-- One active population exactly cancels its drive. The other has negative net input.
example (c : ℝ) (hc : 0 < c) :
    let X : Bool → ℝ := fun b => if b then 1 else -1
    let r : Bool → ℝ := fun b => if b then 1 else 0
    let W : Matrix Bool Bool ℝ := -1
    (W *ᵥ r + X + c • r)⁺ = c • r ∧ r ⬝ᵥ (W *ᵥ r + X) = 0 := by
  intro X r W
  have h : IsSemiBalanced W X r := by
    intro a
    cases a <;> simp [W, X, r, Matrix.neg_mulVec]
  obtain ⟨hlcp, hfix, hscale, _⟩ := semiBalancedState W X r
  exact ⟨(hscale c hc).mp (hfix.mp h), (hlcp.mp h).2.2⟩

-- Zero rate alone cannot compensate for positive input.
example : ¬ IsSemiBalanced (0 : Matrix Unit Unit ℝ) (fun _ => 1) 0 := by
  simp [IsSemiBalanced]

-- An unbounded rectifier under a constant negative drive.
example : IsSemiBalanced (0 : Matrix Unit Unit ℝ) (fun _ => -1) 0 := by
  have hbot : Tendsto (fun x : ℝ => max x 0) atBot (𝓝 0) :=
    tendsto_const_nhds.congr' ((eventually_le_atBot 0).mono fun _ h => (max_eq_right h).symm)
  have htop : Tendsto (fun x : ℝ => max x 0) atTop atTop :=
    tendsto_id.congr' ((eventually_ge_atTop 0).mono fun _ h => (max_eq_left h).symm)
  refine ((semiBalancedState _ _ _).2.2.2 (fun x => max x 0) ⊤ (fun _ => 0)
    (fun _ => le_max_right _ _) (monotone_id.max monotone_const) hbot (by simp)
    (EReal.tendsto_coe_nhds_top_iff.mpr htop) ?_ tendsto_const_nhds
    (fun _ => EReal.coe_lt_top _)).1
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with k hk a
  simp [hk]

-- A capped response attains its ceiling on a positive drive and violates semi-balance.
example :
    (∀ᶠ k : ℝ in atTop, min (max (k * 1) 0) 1 = 1) ∧
    ¬ IsSemiBalanced (0 : Matrix Unit Unit ℝ) (fun _ => 1) (fun _ => 1) := by
  refine ⟨?_, by simp [IsSemiBalanced]⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with k hk
  rw [mul_one, min_eq_right (hk.trans (le_max_left _ _))]

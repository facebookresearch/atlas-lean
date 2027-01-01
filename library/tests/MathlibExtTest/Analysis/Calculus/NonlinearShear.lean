/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Calculus.NonlinearShear
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.ContDiff.Deriv

open NonlinearShear Set
open scoped NNReal ContDiff

local notation "S" f:arg => (Equiv.prodShear (Equiv.refl _) (fun x => Equiv.addRight (f x)))

-- Both planar exercises, including the inverse differential at the image point, on (u,v).
example (f : ℝ → ℝ) {x : ℝ} (hf : DifferentiableAt ℝ f x) (y : ℝ) :
    Function.Bijective (fun p : ℝ × ℝ => (p.1, p.2 + f p.1)) ∧
    (S f).symm ((S f) (x, y)) = (x, y) ∧
    ∀ u v : ℝ, fderiv ℝ (⇑(S f)) (x, y) (u, v) = (u, v + u * deriv f x) ∧
      fderiv ℝ (⇑(S f).symm) (x, y + f x) (u, v) = (u, v - u * deriv f x) := by
  refine ⟨(S f).bijective, (S f).symm_apply_apply _, fun u v => ?_⟩
  obtain ⟨h, hi⟩ := hasFDerivAt_pair y hf.hasDerivAt.hasFDerivAt
  rw [h.fderiv, show (x, y + f x) = (S f) (x, y) from rfl, hi.fderiv]
  exact ⟨rfl, rfl⟩

-- A smooth nonlinear displacement gives a smooth shear and smooth inverse.
example : let f := fun x : ℝ => x ^ 2
    ContDiff ℝ ∞ (⇑(S f)) ∧ ContDiff ℝ ∞ (⇑(S f).symm) :=
  (contDiff_pair_iff (k := ⊤)).mpr (contDiff_id.pow 2)

-- The inverse implication detects lack of C¹ regularity at the kink of |x|.
example : ¬ (ContDiff ℝ 1 (⇑(S (abs : ℝ → ℝ))) ∧ ContDiff ℝ 1 (⇑(S (abs : ℝ → ℝ)).symm)) := by
  intro h
  exact not_differentiableAt_abs_zero ((contDiff_pair_iff.mp h).differentiable one_ne_zero 0)

-- A translation still has Lipschitz constant one, even when the base has just one point.
example : ¬ LipschitzWith 0 (⇑(S (fun _ : Unit => (7 : ℝ)))) := by
  intro h
  have hk := ((lipschitz_iff (f := fun _ : Unit => (7 : ℝ)) 0).1.mp h).1
  norm_num at hk

-- Despite the kink, two is the least Lipschitz constant for each direction in the maximum metric.
example (K : ℝ≥0) : (LipschitzWith K (⇑(S (abs : ℝ → ℝ))) ↔ 2 ≤ K) ∧
    (LipschitzWith K (⇑(S (abs : ℝ → ℝ)).symm) ↔ 2 ≤ K) := by
  have hl : LipschitzWith 1 (abs : ℝ → ℝ) := LipschitzWith.of_dist_le_mul fun x y => by
    simpa [Real.dist_eq] using abs_abs_sub_abs_le_abs_sub x y
  have H : 1 ≤ K ∧ LipschitzWith (K - 1) (abs : ℝ → ℝ) ↔ 2 ≤ K := by
    constructor
    · rintro ⟨hk, h⟩
      have hv := h.dist_le_mul (1 : ℝ) 0
      rw [NNReal.coe_sub hk, NNReal.coe_one] at hv; norm_num [Real.dist_eq] at hv
      exact_mod_cast (by linarith : (2 : ℝ) ≤ K)
    · intro hk
      have : (1 : ℝ≥0) ≤ K := (by norm_num : (1 : ℝ≥0) ≤ 2).trans hk
      refine ⟨this, hl.weaken (NNReal.coe_le_coe.mp ?_)⟩
      rw [NNReal.coe_sub this, NNReal.coe_one]
      have htwo : (2 : ℝ) ≤ K := by exact_mod_cast hk
      linarith
  exact ⟨(lipschitz_iff (f := (abs : ℝ → ℝ)) K).1.trans H,
    (lipschitz_iff (f := (abs : ℝ → ℝ)) K).2.trans H⟩

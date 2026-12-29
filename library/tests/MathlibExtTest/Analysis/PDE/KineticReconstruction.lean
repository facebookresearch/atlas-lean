/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.PDE.KineticReconstructionLoss
import MathlibExt.Analysis.PDE.TwoVelocityTransport
import Mathlib.Tactic.NormNum

/-! # Boundary cells, gain/loss signs, and redundant observations -/

@[expose] public section

open KineticReconstruction Filter MeasureTheory
open scoped Topology

-- Unbounded outer cells meet at the interior cut; the cut belongs to the right cell.
example (k : Fin 2 × Bool → ℝ) (v : Bool) :
    cellRate (fun r : Fin 3 => (r.val : ℝ)) k 1 v = k (1, v) := by
  norm_num [cellRate, Fin.sum_univ_two, Fin.castSucc, Fin.succ]

example (k : Fin 1 × Bool → ℝ) (x : ℝ) :
    cellRate (fun r : Fin 2 => (r.val : ℝ)) k x true = k (0, true) := by simp [cellRate]

-- A unit left-moving mass changes to the right at the right-arrival rate, not the reverse rate.
example (a b : ℝ) : collision (fun v => if v then a else b)
    (fun v => if v then 0 else 1) true = a := by simp [collision]

-- On the degenerate time slab the initial slice determines mildness, even if the field's
-- extension to other times is not measurable. No sign condition on the rates is needed.
example {R : ℕ} (a : Fin (R + 1) → ℝ) (k : Fin R × Bool → ℝ)
    (g : ℝ → ℝ → Bool → ℝ) (hg : g 0 = 0) : IsMildDensity a k 0 0 g := by
  refine ⟨?_, ⟨0, ?_⟩, ?_⟩
  · intro v
    have hz : (fun z : Set.Icc (0 : ℝ) 0 × ℝ => g z.1 z.2 v) = fun _ => 0 := by
      funext z
      simp [le_antisymm z.1.property.2 z.1.property.1, hg]
    rw [hz]
    exact measurable_const
  · intro t ht
    obtain rfl : t = 0 := le_antisymm ht.2 ht.1
    simp [hg]
  · intro t ht v
    obtain rfl : t = 0 := le_antisymm ht.2 ht.1
    simp [hg]

-- Nonzero loss, including the factor 1/(2L), for two genuinely different residuals.
example : loss (fun (l : Bool) (x : ℝ) => if l then x else 2 * x)
    (fun _ => 0) 2 = 5 := by norm_num [loss, Fintype.sum_bool]

-- The coincident-gradient theorem accepts repeated nonlinear measurements, not just linear maps.
example (f : (Bool → ℝ) → ℝ) (k : Bool → ℝ)
    (h : ∀ᶠ p in 𝓝 k, DifferentiableAt ℝ f p)
    (h' : ∀ j, DifferentiableAt ℝ (coordDeriv f j) k) :
    (hessian (loss (fun _ : Bool => f) (fun _ => f k)) k).det = 0 := by
  apply det_hessian_eq_zero_of_repeated_gradient _ _ (a := false) (b := true) (by decide)
  · exact h.mono fun p hp _ => hp
  · exact fun _ j => h' j
  · exact fun _ => rfl

end

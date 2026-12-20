/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.CancerGenomics.SNVMixHardFit

/-! # Checks for the hard-assignment fit of SNVMix1

The tie order of `hardAssignment`, a stopped `hardStep`, the stopping rule of a running pass, and
the start of `hardFit`. -/

public noncomputable section

namespace Domains.Biology.CancerGenomics.SNVMix.HardFitTests

open Domains.Biology.CancerGenomics.SNVMix

-- A three-way tie goes to the first class.
example {T : ℕ} (θ : Parameters) (x : Fin T → Site) (i : Fin T) (c : ℝ)
    (h : ∀ k, θ.mix.weights k * component θ (x i) k = c) : hardAssignment θ x i = 0 := by
  simp [hardAssignment, h]

-- A tie between the second and third classes, above the first, goes to the second.
example {T : ℕ} (θ : Parameters) (x : Fin T → Site) (i : Fin T) (c : ℝ)
    (h0 : θ.mix.weights 0 * component θ (x i) 0 < c)
    (h1 : θ.mix.weights 1 * component θ (x i) 1 = c)
    (h2 : θ.mix.weights 2 * component θ (x i) 2 = c) : hardAssignment θ x i = 1 := by
  simp [hardAssignment, h1, h2, not_le.mpr h0]

-- A strictly largest third weight goes to the third class.
example {T : ℕ} (θ : Parameters) (x : Fin T → Site) (i : Fin T)
    (h0 : θ.mix.weights 0 * component θ (x i) 0 < θ.mix.weights 2 * component θ (x i) 2)
    (h1 : θ.mix.weights 1 * component θ (x i) 1 < θ.mix.weights 2 * component θ (x i) 2) :
    hardAssignment θ x i = 2 := by
  simp [hardAssignment, not_le.mpr h0, not_le.mpr h1]

-- A stopped fit stays put.
example {T : ℕ} (p : Prior) (x : Fin T → Site) (ha : ∀ k, 1 ≤ p.alpha k)
    (hb : ∀ k, 1 ≤ p.beta k) (s : HardFitState T) (h : s.running = false) :
    hardStep p x ha hb s = s := by
  simp [hardStep, h]

-- A running pass keeps running exactly when the complete-data score strictly increases.
example {T : ℕ} (p : Prior) (x : Fin T → Site) (ha : ∀ k, 1 ≤ p.alpha k)
    (hb : ∀ k, 1 ≤ p.beta k) (s : HardFitState T) (h : s.running = true) :
    (hardStep p x ha hb s).running = true ↔
      completeScore p x s.assignment s.parameters <
        completeScore p x (hardStep p x ha hb s).assignment (hardStep p x ha hb s).parameters := by
  simp [hardStep, h]

-- The fit starts running at the prior means, assigned under them.
example {T : ℕ} (p : Prior) (x : Fin T → Site) (ha : ∀ k, 1 ≤ p.alpha k)
    (hb : ∀ k, 1 ≤ p.beta k) :
    hardFit p x ha hb 0 = ⟨initial p, hardAssignment (initial p) x, true⟩ := rfl

end Domains.Biology.CancerGenomics.SNVMix.HardFitTests

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.PatternFormation.StrongTetherObstacleDensity

/-! # Tests for the strong-tether obstacle density model -/

namespace DomainsTest.Biology.StrongTetherObstacleDensity

open WantedExt.Biology.StrongTetherObstacleDensityWanted

-- Without the tether parameter the displacement is the identity.
example {n : ℕ} (η : ℝ) (r : Space n → ℝ → ℝ) (t : ℝ) (x : Space n) :
    displacement η 0 r t x = x := by
  simp [displacement]

-- The expansion remainder of `F₀ + γF₁ + γ²F₂` itself is zero.
example {n : ℕ} (F : ℝ → Fin 3 → Space n → Space n → ℝ → ℝ) (γ δ : ℝ) (x y : Space n) (t : ℝ) :
    expansionRemainder (fun γ δ x y t => F δ 0 x y t + γ * F δ 1 x y t + γ ^ 2 * F δ 2 x y t)
      F γ δ x y t = 0 := by
  simp [expansionRemainder]

end DomainsTest.Biology.StrongTetherObstacleDensity

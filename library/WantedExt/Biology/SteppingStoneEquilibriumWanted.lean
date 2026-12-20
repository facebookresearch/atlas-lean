/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Algebra.LinearRecurrence
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

namespace WantedExt.Biology.SteppingStoneEquilibriumWanted

open scoped Topology

/-- **Equilibrium correlations in the one-dimensional stepping-stone model.**
For positive nearest-neighbor and long-range migration rates whose sum is at most one,
the two decaying characteristic roots lie in `(0, 1)` and `(-1, 0)`. A real correlation
sequence normalized at zero, vanishing at infinity, and satisfying the interior and
boundary equilibrium equations has the stated two-root closed form at every natural index.
Conditionally on positive effective population size, a mean allele frequency in `[0, 1]`,
and the variance equilibrium equation, the variance has the stated closed form.

Source: M. Kimura and G. H. Weiss, "The stepping stone model of population structure and the
decrease of genetic correlation with distance", Genetics 49 (1964), 561–576, pp. 563–564,
equations (1.3)–(1.10), https://doi.org/10.1093/genetics/49.4.561. -/
theorem_wanted stepping_stone_equilibrium (m₁ mInf : ℝ)
    (hm₁ : 0 < m₁) (hmInf : 0 < mInf) (hm : m₁ + mInf ≤ 1) :
    let α : ℝ := 1 - m₁ - mInf
    let β : ℝ := m₁ / 2
    let R₁ : ℝ := Real.sqrt ((1 + α) ^ 2 - (2 * β) ^ 2)
    let R₂ : ℝ := Real.sqrt ((1 - α) ^ 2 - (2 * β) ^ 2)
    let lambda₂ : ℝ := ((1 - α) - R₂) / (2 * β)
    let lambda₄ : ℝ := -((1 + α) - R₁) / (2 * β)
    let C₂ : ℝ := R₁ / (R₁ + R₂)
    let C₄ : ℝ := R₂ / (R₁ + R₂)
    let C₀ : ℝ := 2 * R₁ * R₂ / (R₁ + R₂)
    (0 < lambda₂ ∧ lambda₂ < 1) ∧ (-1 < lambda₄ ∧ lambda₄ < 0) ∧
    ∀ (r : ℕ → ℝ) (hr₀ : r 0 = 1)
      (hr_lim : Filter.Tendsto r Filter.atTop (𝓝 0))
      (hr_rec : ∀ k : ℕ, 2 ≤ k →
        (α ^ 2 + 2 * β ^ 2 - 1) * r k +
          2 * α * β * (r (k + 1) + r (k - 1)) +
          β ^ 2 * (r (k + 2) + r (k - 2)) = 0)
      (hr_boundary : (α ^ 2 + 2 * β ^ 2 - 1) * r 1 +
        2 * α * β * (r 2 + 1) + β ^ 2 * (r 3 + r 1) = 0),
      (∀ k : ℕ, r k = C₂ * lambda₂ ^ k + C₄ * lambda₄ ^ k) ∧
      (∀ (Nₑ pBar Vₚ : ℝ) (hNₑ : 0 < Nₑ) (hp₀ : 0 ≤ pBar) (hp₁ : pBar ≤ 1)
        (hvariance : Vₚ * (1 - α ^ 2 - 4 * α * β * r 1 -
          2 * β ^ 2 * (1 + r 2) + 1 / (2 * Nₑ)) = pBar * (1 - pBar) / (2 * Nₑ)),
        Vₚ = pBar * (1 - pBar) / (1 + 2 * Nₑ * C₀))

end WantedExt.Biology.SteppingStoneEquilibriumWanted

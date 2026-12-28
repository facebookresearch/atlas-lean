/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.LocalMinMaxEquilibrium

open MathlibExt.GameTheory.LocalMinMax

variable {d₁ d₂ m : ℕ}
  {g : Fin m → (EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂)) →ᵃ[ℝ] ℝ}

/-- With `ε = 0` no point is an equilibrium: staying put is a feasible move within `δ ≥ 0`. -/
example (f : EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₂) → ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (x : EuclideanSpace ℝ (Fin d₁)) (y : EuclideanSpace ℝ (Fin d₂)) :
    ¬ IsLocalMinMaxEquilibrium f g 0 δ x y := by
  rw [isLocalMinMaxEquilibrium_iff]
  rintro ⟨h, hx, -⟩
  simpa using hx x h (by simpa using hδ)

/-- A constant objective is `1`-Lipschitz, so every feasible point is a `(1, 1/2)`-local min-max
equilibrium by the trivial regime. -/
example (c : ℝ) {x : EuclideanSpace ℝ (Fin d₁)} {y : EuclideanSpace ℝ (Fin d₂)}
    (h : IsFeasible g x y) : IsLocalMinMaxEquilibrium (fun _ _ => c) g 1 (1 / 2) x y :=
  isLocalMinMaxEquilibrium_of_isFeasible (G := 1)
    (fun _ _ _ _ _ _ => by simp) one_pos (by norm_num) h

/-- Feasibility unfolds to the two unit cubes and the constraints. -/
example {x : EuclideanSpace ℝ (Fin d₁)} {y : EuclideanSpace ℝ (Fin d₂)} (h : IsFeasible g x y) :
    ∀ j, g j (x, y) ≤ 0 :=
  (isFeasible_iff.mp h).2.2

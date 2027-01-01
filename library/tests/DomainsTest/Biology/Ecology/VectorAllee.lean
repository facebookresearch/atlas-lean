/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.VectorAllee

/-!
# Tests for the vector Allee effect in a mosquito model

The extinction state is checked to be an equilibrium, the aquatic component of the reduced field
to grow with the fed females on $\Omega$, every equilibrium in $\Omega$ below the Allee threshold
to be the extinction state, and the two positive equilibria above it to be ordered; the
monotone dependence of the roots is applied once.
-/

open Domains.Biology.Ecology.VectorAllee

variable (P : Params) (hR : P.R < 1)

-- The extinction state is an equilibrium of the reduced model.
example : reducedField P 0 = 0 := (equilibria P hR).1

-- On `Ω`, the aquatic component grows with the human-fed females `R_H` (coordinate `5`).
example (x : Fin 7 → ℝ) (hx : x ∈ omegaSet P) :
    ∃ c, 0 ≤ c ∧ HasDerivAt (fun t : ℝ => reducedField P (x + t • Pi.single 5 1) 0) c 0 :=
  reducedField_cooperative P hx (by decide)

-- Below the Allee threshold, an equilibrium in `Ω` is the extinction state.
example (h : P.rhoD hR < P.Nstar) (x : Fin 7 → ℝ) (hx : x ∈ omegaSet P)
    (hfx : reducedField P x = 0) : x = 0 :=
  ((equilibria_count P hR).1 h x hx).1 hfx

-- Above the Allee threshold, the two positive equilibria have ordered aquatic levels.
example (h : P.Nstar < P.rhoD hR) : ∃ A₁ A₂ : ℝ, 0 < A₁ ∧ A₁ < A₂ ∧ A₂ < P.LP := by
  obtain ⟨A₁, A₂, h₁, -, h12, hL, -⟩ := (equilibria_count P hR).2.2 h
  exact ⟨A₁, A₂, h₁, h12, hL⟩

-- Raising `ρ𝒟` from `x` to `y` moves the smaller root down and the larger root up.
example (x y A₁ A₂ B₁ B₂ : ℝ) (hx : P.Nstar ≤ x) (hxy : x < y) (hA : A₁ ≤ A₂) (hB : B₁ ≤ B₂)
    (hfA : ∀ t, (1 / P.LP * x + 1) * t ^ 2 + (P.Gamma + P.Delta - x) * t + P.Gamma * P.Delta =
      (1 / P.LP * x + 1) * (t - A₁) * (t - A₂))
    (hfB : ∀ t, (1 / P.LP * y + 1) * t ^ 2 + (P.Gamma + P.Delta - y) * t + P.Gamma * P.Delta =
      (1 / P.LP * y + 1) * (t - B₁) * (t - B₂)) :
    B₁ < A₁ ∧ A₂ < B₂ :=
  (roots_monotone P).1 x y A₁ A₂ B₁ B₂ hx hxy hA hB hfA hfB

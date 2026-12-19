/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.NormalizedTheta

open Complex Matrix
open scoped Real

variable {g : ℕ}

-- Every `z ∈ ℂ^g` is `τ p + q` for exactly one pair of real vectors.
example {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ ∈ Siegel.upperHalfSpace g) (z : Fin g → ℂ) :
    ∃! pq : (Fin g → ℝ) × (Fin g → ℝ), τ *ᵥ (ofReal ∘ pq.1) + ofReal ∘ pq.2 = z :=
  Siegel.existsUnique_mulVec_add hτ z

-- The normalized theta function through the Riemann theta function.
example {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ ∈ Siegel.upperHalfSpace g) (z : Fin g → ℂ) :
    Siegel.normalizedTheta τ z = (((2 : ℝ) • τ.map im).det ^ (1 / 4 : ℝ) : ℝ) *
      cexp (π * I * ((ofReal ∘ Siegel.coordP τ z) ⬝ᵥ τ *ᵥ (ofReal ∘ Siegel.coordP τ z))) *
        Javanpeykar.riemannTheta z τ :=
  Siegel.normalizedTheta_eq hτ z

-- The printed series, at any decomposition `z = τ p + q`.
example {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ ∈ Siegel.upperHalfSpace g) (p q : Fin g → ℝ) :
    Siegel.normalizedTheta τ (τ *ᵥ (ofReal ∘ p) + ofReal ∘ q) =
      (((2 : ℝ) • τ.map im).det ^ (1 / 4 : ℝ) : ℝ) *
        ∑' n : Fin g → ℤ, cexp (π * I * ((ofReal ∘ fun i ↦ (n i : ℝ) + p i) ⬝ᵥ
          τ *ᵥ (ofReal ∘ fun i ↦ (n i : ℝ) + p i)) +
            2 * π * I * ((ofReal ∘ fun i ↦ (n i : ℝ)) ⬝ᵥ (ofReal ∘ q))) :=
  Siegel.normalizedTheta_mulVec_add hτ p q

-- The series converges absolutely.
example {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ ∈ Siegel.upperHalfSpace g) (p q : Fin g → ℝ) :
    Summable fun n ↦ ‖Siegel.normalizedThetaTerm τ p q n‖ :=
  Siegel.summable_norm_normalizedThetaTerm hτ p q

-- `F_τ` is continuous in `(p, q)`.
example {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ ∈ Siegel.upperHalfSpace g) :
    Continuous fun pq : (Fin g → ℝ) × (Fin g → ℝ) ↦
      Siegel.normalizedTheta τ (τ *ᵥ (ofReal ∘ pq.1) + ofReal ∘ pq.2) :=
  Siegel.continuous_normalizedTheta_mulVec_add hτ

-- `|F_τ|` is invariant under the period lattice.
example {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ ∈ Siegel.upperHalfSpace g) (z : Fin g → ℂ)
    (m n : Fin g → ℤ) :
    ‖Siegel.normalizedTheta τ (z + (τ *ᵥ (fun i ↦ (m i : ℂ)) + fun i ↦ (n i : ℂ)))‖ =
      ‖Siegel.normalizedTheta τ z‖ :=
  Siegel.norm_normalizedTheta_add_lattice hτ z m n

-- `ϑ_τ` is holomorphic.
example {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ ∈ Siegel.upperHalfSpace g) :
    Differentiable ℂ (Siegel.appellHumbertTheta τ) :=
  Siegel.differentiable_appellHumbertTheta hτ

-- `|ϑ_τ(z)| = |F_τ(z)| exp(π/2 H(z, z))`, with `H(z, z)` real.
example {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ ∈ Siegel.upperHalfSpace g) (z : Fin g → ℂ) :
    ‖Siegel.appellHumbertTheta τ z‖ = ‖Siegel.normalizedTheta τ z‖ *
        Real.exp (π / 2 * (Siegel.appellHumbertForm τ z z).re) ∧
      (Siegel.appellHumbertForm τ z z).im = 0 :=
  ⟨Siegel.norm_appellHumbertTheta hτ z, Siegel.im_appellHumbertForm_self hτ z⟩

-- The functional equation of `ϑ_τ` for the Appell–Humbert data.
example {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ ∈ Siegel.upperHalfSpace g) (z : Fin g → ℂ)
    (m n : Fin g → ℤ) :
    let ω : Fin g → ℂ := τ *ᵥ (fun i ↦ (m i : ℂ)) + fun i ↦ (n i : ℂ)
    Siegel.appellHumbertTheta τ (z + ω) = Siegel.appellHumbertTheta τ z *
      Siegel.appellHumbertChar m n *
        cexp (π * Siegel.appellHumbertForm τ ω z + π / 2 * Siegel.appellHumbertForm τ ω ω) :=
  Siegel.appellHumbertTheta_add_lattice hτ z m n

-- The `L²` normalization over `(ℝ^g / ℤ^g)²`, represented by `[0, 1)^g × [0, 1)^g`.
example {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ ∈ Siegel.upperHalfSpace g) :
    ∫ pq in (Set.univ.pi fun _ ↦ Set.Ico (0 : ℝ) 1) ×ˢ (Set.univ.pi fun _ ↦ Set.Ico (0 : ℝ) 1),
      ‖Siegel.normalizedTheta τ (τ *ᵥ (ofReal ∘ pq.1) + ofReal ∘ pq.2)‖ ^ 2 = 1 :=
  Siegel.integral_norm_sq_normalizedTheta hτ

-- For `g = 1`, `p = Im z / Im τ`.
example (τ : Matrix (Fin 1) (Fin 1) ℂ) (z : Fin 1 → ℂ) :
    Siegel.coordP τ z 0 = (z 0).im / (τ 0 0).im := by
  simp [Siegel.coordP, mulVec, dotProduct, div_eq_inv_mul]

-- For `g = 0`, `F_τ = 1`.
example (τ : Matrix (Fin 0) (Fin 0) ℂ) (z : Fin 0 → ℂ) : Siegel.normalizedTheta τ z = 1 := by
  simp [Siegel.normalizedTheta, Siegel.normalizedThetaTerm, dotProduct]

-- `χ(τ m + n) = (-1)^{ᵗm n}`: for `g = 1`, `m = n = 1` gives `-1`.
example : Siegel.appellHumbertChar (g := 1) 1 1 = -1 := by
  simp [Siegel.appellHumbertChar, dotProduct]

-- `‖θ‖(τ, z)² = 2^{-g/2} |F_τ(z)|²`.
example {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ ∈ Siegel.upperHalfSpace g) (z : Fin g → ℂ) :
    Siegel.thetaNorm τ z ^ 2 = (2 : ℝ) ^ (-(g : ℝ) / 2) * ‖Siegel.normalizedTheta τ z‖ ^ 2 :=
  Siegel.thetaNorm_sq_eq_two_rpow_mul_norm_sq_normalizedTheta hτ z

-- The `L²` normalization of `‖θ‖`: in genus two the integral of `‖θ‖²` over the torus is `1/2`.
example {τ : Matrix (Fin 2) (Fin 2) ℂ} (hτ : τ ∈ Siegel.upperHalfSpace 2) :
    ∫ pq in (Set.univ.pi fun _ ↦ Set.Ico (0 : ℝ) 1) ×ˢ (Set.univ.pi fun _ ↦ Set.Ico (0 : ℝ) 1),
      Siegel.thetaNorm τ (τ *ᵥ (ofReal ∘ pq.1) + ofReal ∘ pq.2) ^ 2 = 1 / 2 := by
  rw [Siegel.integral_thetaNorm_sq_mulVec_add hτ]
  norm_num [Real.rpow_neg_one]

-- On Siegel's fundamental domain, the properties of `F_τ` and `ϑ_τ` in one statement: the `L²`
-- normalization and the absolute value of `ϑ_τ`.
example {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ ∈ Siegel.fundamentalDomain g) (z : Fin g → ℂ) :
    (∫ pq in (Set.univ.pi fun _ ↦ Set.Ico (0 : ℝ) 1) ×ˢ (Set.univ.pi fun _ ↦ Set.Ico (0 : ℝ) 1),
      ‖Siegel.normalizedTheta τ (τ *ᵥ (ofReal ∘ pq.1) + ofReal ∘ pq.2)‖ ^ 2 = 1) ∧
    ‖Siegel.appellHumbertTheta τ z‖ = ‖Siegel.normalizedTheta τ z‖ *
      Real.exp (π / 2 * (Siegel.appellHumbertForm τ z z).re) :=
  ⟨(Siegel.normalizedTheta_properties_of_mem_fundamentalDomain hτ).1,
    ((Siegel.normalizedTheta_properties_of_mem_fundamentalDomain hτ).2.2.2.2 z).2⟩

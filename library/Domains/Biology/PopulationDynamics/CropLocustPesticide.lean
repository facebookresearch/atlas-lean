/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.LinearizedInstability

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Equilibria and locust invasion in the crop–locust–pesticide model

* `equilibria`: for positive parameters with $\sigma < r$, the crop–locust–pesticide model has the
  trivial equilibrium, the locust-free equilibrium with total crop $K(r - \sigma)/r$ and a positive
  coexistence equilibrium.
* `unstable`: for positive parameters with $\sigma < r$, the trivial and the locust-free equilibria
  are unstable; at each the Jacobian has a positive eigenvalue, $r - \sigma$ and the locust growth
  rate $\xi\beta K(r - \sigma)/r$.
-/

public section

namespace Domains.Biology.PopulationDynamics.CropLocustPesticide

open Matrix

/-- **Crop–locust–pesticide parameters.** The setting of the page, used by the theorems below:
positive crop growth rate $r$, carrying capacity $K$, maturation rate $\sigma < r$, harvest rate
$hE$ (the product of $h$ and $E$), consumption rate $\beta$, conversion efficiency $\xi$, locust
self-limitation $\mu$, pesticide kill coefficient $\varphi\gamma$, spray rate $\theta$ and pesticide
depletion rate $\theta_0$. The vector field itself needs only $K > 0$; this structure does not
require any relation among the rates other than $\sigma < r$.

Source: as defined on the repository page [Equilibria and locust invasion in the
crop–locust–pesticide model](https://github.com/facebookresearch/atlas-lean/blob/c9d567d5bb8fe078e5c2518fac2f20294e517544/graph/roadmap/Biology/population-dynamics/lotka-volterra-predator-prey-model/interacting-species/crop-locust-pesticide-model/equilibria-and-locust-invasion-in-the-crop-locust-pesticide-model.md),
which credits [Mamo DK, Bedane DS, *Modelling the effect of desert locust infestation on crop
production with intervention measures* (Section 2, Eq. (1); Section 3, Eqs. (3)–(11) and
Theorems 1–3)][mamo2021modelling] (not read; unverified). -/
structure Params where
  /-- The crop growth rate $r$. -/
  r : ℝ
  /-- The carrying capacity $K$. -/
  K : ℝ
  /-- The maturation rate $\sigma$. -/
  σ : ℝ
  /-- The factor $h$ of the harvest rate $hE$. -/
  h : ℝ
  /-- The factor $E$ of the harvest rate $hE$. -/
  E : ℝ
  /-- The consumption rate $\beta$. -/
  β : ℝ
  /-- The conversion efficiency $\xi$. -/
  ξ : ℝ
  /-- The locust self-limitation $\mu$. -/
  μ : ℝ
  /-- The factor $\varphi$ of the pesticide kill coefficient $\varphi\gamma$. -/
  φ : ℝ
  /-- The factor $\gamma$ of the pesticide kill coefficient $\varphi\gamma$. -/
  γ : ℝ
  /-- The spray rate $\theta$. -/
  θ : ℝ
  /-- The pesticide depletion rate $\theta_0$. -/
  θ₀ : ℝ
  /-- The crop growth rate is positive. -/
  r_pos : 0 < r
  /-- The carrying capacity is positive. -/
  K_pos : 0 < K
  /-- The maturation rate is positive. -/
  σ_pos : 0 < σ
  /-- The factor $h$ is positive. -/
  h_pos : 0 < h
  /-- The factor $E$ is positive. -/
  E_pos : 0 < E
  /-- The consumption rate is positive. -/
  β_pos : 0 < β
  /-- The conversion efficiency is positive. -/
  ξ_pos : 0 < ξ
  /-- The locust self-limitation is positive. -/
  μ_pos : 0 < μ
  /-- The factor $\varphi$ is positive. -/
  φ_pos : 0 < φ
  /-- The factor $\gamma$ is positive. -/
  γ_pos : 0 < γ
  /-- The spray rate is positive. -/
  θ_pos : 0 < θ
  /-- The pesticide depletion rate is positive. -/
  θ₀_pos : 0 < θ₀
  /-- Maturation is slower than crop growth. -/
  σ_lt_r : σ < r

/-- **The crop–locust–pesticide vector field.** For a crop growth rate $r$, a carrying capacity
$K > 0$, a maturation rate $\sigma$, a harvest rate $hE$, a consumption rate $\beta$, a conversion
efficiency $\xi$, a locust self-limitation $\mu$, a pesticide kill coefficient $\varphi\gamma$, a
spray rate $\theta$ and a pesticide depletion rate $\theta_0$, the right-hand side at the state
$(C, M, L, P)$ of premature crop, mature crop, locusts and pesticide:
$\dot C = rC(1 - (C + M)/K) - \sigma C - \beta CL$,
$\dot M = \sigma C(1 - (C + M)/K) - hEM - \beta ML$,
$\dot L = \xi\beta(M + C)L - \varphi\gamma PL - \mu L^2$ and $\dot P = \theta L - \theta_0 P$.
It does not require the rates other than $K$ to be positive, or $\sigma < r$.

Source: as defined on the repository page [Equilibria and locust invasion in the
crop–locust–pesticide model](https://github.com/facebookresearch/atlas-lean/blob/c9d567d5bb8fe078e5c2518fac2f20294e517544/graph/roadmap/Biology/population-dynamics/lotka-volterra-predator-prey-model/interacting-species/crop-locust-pesticide-model/equilibria-and-locust-invasion-in-the-crop-locust-pesticide-model.md),
which credits [Mamo DK, Bedane DS, *Modelling the effect of desert locust infestation on crop
production with intervention measures* (Section 2, Eq. (1); Section 3, Eqs. (3)–(11) and
Theorems 1–3)][mamo2021modelling] (not read; unverified). -/
noncomputable def field (r : ℝ) (K : Set.Ioi (0 : ℝ)) (σ h E β ξ μ φ γ θ θ₀ : ℝ) (x : Fin 4 → ℝ) :
    Fin 4 → ℝ :=
  ![r * x 0 * (1 - (x 0 + x 1) / K) - σ * x 0 - β * x 0 * x 2,
    σ * x 0 * (1 - (x 0 + x 1) / K) - h * E * x 1 - β * x 1 * x 2,
    ξ * β * (x 1 + x 0) * x 2 - φ * γ * x 3 * x 2 - μ * x 2 ^ 2,
    θ * x 2 - θ₀ * x 3]

theorem field_apply (r : ℝ) (K : Set.Ioi (0 : ℝ)) (σ h E β ξ μ φ γ θ θ₀ : ℝ) (x : Fin 4 → ℝ) :
    field r K σ h E β ξ μ φ γ θ θ₀ x =
      ![r * x 0 * (1 - (x 0 + x 1) / K) - σ * x 0 - β * x 0 * x 2,
        σ * x 0 * (1 - (x 0 + x 1) / K) - h * E * x 1 - β * x 1 * x 2,
        ξ * β * (x 1 + x 0) * x 2 - φ * γ * x 3 * x 2 - μ * x 2 ^ 2,
        θ * x 2 - θ₀ * x 3] := by
  rw [field]

section Proofs

variable (r : ℝ) (K : Set.Ioi (0 : ℝ)) (σ h E β ξ μ φ γ θ θ₀ : ℝ)

-- The Jacobian matrix of the field at `x`.
private noncomputable def jac (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![r * (1 - (x 0 + x 1) / K) - r * x 0 / K - σ - β * x 2, -(r * x 0 / K), -(β * x 0), 0;
    σ * (1 - (x 0 + x 1) / K) - σ * x 0 / K, -(σ * x 0 / K) - h * E - β * x 2, -(β * x 1), 0;
    ξ * β * x 2, ξ * β * x 2, ξ * β * (x 1 + x 0) - φ * γ * x 3 - 2 * (μ * x 2), -(φ * γ * x 2);
    0, 0, θ, -θ₀]

private theorem hasFDerivAt_field (x : Fin 4 → ℝ) :
    HasFDerivAt (field r K σ h E β ξ μ φ γ θ θ₀)
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (jac r K σ h E β ξ μ φ γ θ θ₀ x))) x := by
  have h0 := hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 4) x
  have h1 := hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 4) x
  have h2 := hasFDerivAt_apply (𝕜 := ℝ) (2 : Fin 4) x
  have h3 := hasFDerivAt_apply (𝕜 := ℝ) (3 : Fin 4) x
  have hc := hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) x
  rw [hasFDerivAt_pi']
  intro i
  fin_cases i
  · refine ((((h0.const_mul r).mul (hc.sub ((h0.add h1).mul_const (K : ℝ)⁻¹))).sub
      (h0.const_mul σ)).sub ((h0.const_mul β).mul h2)).congr_fderiv ?_ |>.congr_of_eventuallyEq ?_
    · ext v
      simp [jac, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_four]
      ring
    · exact Filter.Eventually.of_forall fun y => by simp [field_apply, div_eq_mul_inv]
  · refine ((((h0.const_mul σ).mul (hc.sub ((h0.add h1).mul_const (K : ℝ)⁻¹))).sub
      (h1.const_mul (h * E))).sub ((h1.const_mul β).mul h2)).congr_fderiv ?_
      |>.congr_of_eventuallyEq ?_
    · ext v
      simp [jac, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_four]
      ring
    · exact Filter.Eventually.of_forall fun y => by simp [field_apply, div_eq_mul_inv]
  · refine (((((h1.add h0).const_mul (ξ * β)).mul h2).sub ((h3.const_mul (φ * γ)).mul h2)).sub
      ((h2.pow 2).const_mul μ)).congr_fderiv ?_ |>.congr_of_eventuallyEq ?_
    · ext v
      simp [jac, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_four]
      ring
    · exact Filter.Eventually.of_forall fun y => by simp [field_apply]
  · refine ((h2.const_mul θ).sub (h3.const_mul θ₀)).congr_fderiv ?_ |>.congr_of_eventuallyEq ?_
    · ext v
      simp [jac, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_four]
      ring
    · exact Filter.Eventually.of_forall fun y => by simp [field_apply]

private theorem contDiff_field : ContDiff ℝ 1 (field r K σ h E β ξ μ φ γ θ θ₀) := by
  rw [contDiff_pi]
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0))) <;>
    simp only [field_apply, Matrix.cons_val_zero, Matrix.cons_val_succ] <;> fun_prop

-- A row of the form `μ eᵢ` puts `μ` in the spectrum.
private theorem mem_spectrum_of_row {A : Matrix (Fin 4) (Fin 4) ℝ} (i : Fin 4) {μ : ℝ}
    (hA : ∀ j, A i j = if j = i then μ else 0) :
    (μ : ℂ) ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)) := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
  refine Matrix.det_eq_zero_of_row_eq_zero i fun j => ?_
  rw [Algebra.algebraMap_eq_smul_one, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.map_apply, hA j]
  by_cases hij : j = i
  · subst hij
    simp
  · simp [hij, Ne.symm hij]

end Proofs

/-- **Equilibria of the crop–locust–pesticide model.** Let $C$, $M$, $L$ and $P$ be the premature
crop, mature crop, locust and pesticide levels, evolving by
$\dot C = rC(1 - (C + M)/K) - \sigma C - \beta CL$,
$\dot M = \sigma C(1 - (C + M)/K) - hEM - \beta ML$,
$\dot L = \xi\beta(M + C)L - \varphi\gamma PL - \mu L^2$ and $\dot P = \theta L - \theta_0 P$,
with positive crop growth rate $r$, carrying capacity $K$, maturation rate $\sigma < r$, harvest
rate $hE$ (the product of $h$ and $E$), consumption rate $\beta$, conversion efficiency $\xi$,
locust self-limitation $\mu$, pesticide kill coefficient $\varphi\gamma$, spray rate $\theta$ and
pesticide depletion rate $\theta_0$. The right-hand side vanishes at $E_0 = (0, 0, 0, 0)$ and at
the locust-free equilibrium

$$
E_1 = \Big(\frac{hEK(r-\sigma)}{hEr + \sigma^2},\ \frac{K\sigma^2(r-\sigma)}{r(hEr+\sigma^2)},
\ 0,\ 0\Big),
$$

whose crop coordinates are positive with total $K(r - \sigma)/r$; and there is a positive
coexistence equilibrium $E_2 = (C^*, M^*, L^*, P^*)$ with
$L^* = \beta\theta_0K\xi(r-\sigma)/(\beta^2\theta_0K\xi + \gamma\theta r\varphi + \theta_0\mu r)$,
$P^* = (\theta/\theta_0)L^*$ and $C^* + M^* = (K/r)(r - \sigma - \beta L^*)$.

Source: derived here from the repository page [Equilibria and locust invasion in the
crop–locust–pesticide model](https://github.com/facebookresearch/atlas-lean/blob/c9d567d5bb8fe078e5c2518fac2f20294e517544/graph/roadmap/Biology/population-dynamics/lotka-volterra-predator-prey-model/interacting-species/crop-locust-pesticide-model/equilibria-and-locust-invasion-in-the-crop-locust-pesticide-model.md),
which credits [Mamo DK, Bedane DS, *Modelling the effect of desert locust infestation on crop
production with intervention measures* (Section 2, Eq. (1); Section 3, Eqs. (3)–(11) and
Theorems 1–3)][mamo2021modelling] (not read; unverified). -/
theorem equilibria (P : Params) :
    field P.r ⟨P.K, P.K_pos⟩ P.σ P.h P.E P.β P.ξ P.μ P.φ P.γ P.θ P.θ₀ 0 = 0 ∧
    field P.r ⟨P.K, P.K_pos⟩ P.σ P.h P.E P.β P.ξ P.μ P.φ P.γ P.θ P.θ₀
      ![P.h * P.E * P.K * (P.r - P.σ) / (P.h * P.E * P.r + P.σ ^ 2),
        P.K * P.σ ^ 2 * (P.r - P.σ) / (P.r * (P.h * P.E * P.r + P.σ ^ 2)), 0, 0] = 0 ∧
    0 < P.h * P.E * P.K * (P.r - P.σ) / (P.h * P.E * P.r + P.σ ^ 2) ∧
    0 < P.K * P.σ ^ 2 * (P.r - P.σ) / (P.r * (P.h * P.E * P.r + P.σ ^ 2)) ∧
    P.h * P.E * P.K * (P.r - P.σ) / (P.h * P.E * P.r + P.σ ^ 2) +
      P.K * P.σ ^ 2 * (P.r - P.σ) / (P.r * (P.h * P.E * P.r + P.σ ^ 2)) =
        P.K * (P.r - P.σ) / P.r ∧
    ∃ C M : ℝ, 0 < C ∧ 0 < M ∧
      0 < P.β * P.θ₀ * P.K * P.ξ * (P.r - P.σ) /
        (P.β ^ 2 * P.θ₀ * P.K * P.ξ + P.γ * P.θ * P.r * P.φ + P.θ₀ * P.μ * P.r) ∧
      C + M = P.K / P.r * (P.r - P.σ - P.β * (P.β * P.θ₀ * P.K * P.ξ * (P.r - P.σ) /
        (P.β ^ 2 * P.θ₀ * P.K * P.ξ + P.γ * P.θ * P.r * P.φ + P.θ₀ * P.μ * P.r))) ∧
      field P.r ⟨P.K, P.K_pos⟩ P.σ P.h P.E P.β P.ξ P.μ P.φ P.γ P.θ P.θ₀
        ![C, M, P.β * P.θ₀ * P.K * P.ξ * (P.r - P.σ) /
          (P.β ^ 2 * P.θ₀ * P.K * P.ξ + P.γ * P.θ * P.r * P.φ + P.θ₀ * P.μ * P.r),
        P.θ / P.θ₀ * (P.β * P.θ₀ * P.K * P.ξ * (P.r - P.σ) /
          (P.β ^ 2 * P.θ₀ * P.K * P.ξ + P.γ * P.θ * P.r * P.φ + P.θ₀ * P.μ * P.r))] = 0 := by
  have hr := P.r_pos
  have hK := P.K_pos
  have hσ := P.σ_pos
  have hh := P.h_pos
  have hE := P.E_pos
  have hβ := P.β_pos
  have hξ := P.ξ_pos
  have hμ := P.μ_pos
  have hφ := P.φ_pos
  have hγ := P.γ_pos
  have hθ := P.θ_pos
  have hθ₀ := P.θ₀_pos
  have hrσ := sub_pos.2 P.σ_lt_r
  have hden : 0 < P.h * P.E * P.r + P.σ ^ 2 := by positivity
  set C₁ := P.h * P.E * P.K * (P.r - P.σ) / (P.h * P.E * P.r + P.σ ^ 2) with hC₁
  set M₁ := P.K * P.σ ^ 2 * (P.r - P.σ) / (P.r * (P.h * P.E * P.r + P.σ ^ 2)) with hM₁
  have hCM₁ : C₁ + M₁ = P.K * (P.r - P.σ) / P.r := by
    rw [hC₁, hM₁]
    field_simp
  have hcrowd₁ : 1 - (C₁ + M₁) / P.K = P.σ / P.r := by
    rw [hCM₁]
    field_simp
    ring
  refine ⟨?_, ?_, by positivity, by positivity, hCM₁, ?_⟩
  · funext i
    fin_cases i <;> simp [field_apply]
  · have c0 : P.r * C₁ * (1 - (C₁ + M₁) / P.K) - P.σ * C₁ - P.β * C₁ * 0 = 0 := by
      rw [hcrowd₁]
      field_simp
      ring
    have c1 : P.σ * C₁ * (1 - (C₁ + M₁) / P.K) - P.h * P.E * M₁ - P.β * M₁ * 0 = 0 := by
      rw [hcrowd₁, hC₁, hM₁]
      field_simp
      ring
    funext i
    fin_cases i
    · simpa [field_apply] using c0
    · simpa [field_apply] using c1
    · simp [field_apply]
    · simp [field_apply]
  · set D := P.β ^ 2 * P.θ₀ * P.K * P.ξ + P.γ * P.θ * P.r * P.φ + P.θ₀ * P.μ * P.r with hD
    have hD0 : 0 < D := by positivity
    set L := P.β * P.θ₀ * P.K * P.ξ * (P.r - P.σ) / D with hL
    have hL0 : 0 < L := by positivity
    have hβL : P.β * L < P.r - P.σ := by
      rw [hL, mul_div_assoc', div_lt_iff₀ hD0, hD]
      nlinarith [mul_pos hrσ (by positivity : 0 < P.γ * P.θ * P.r * P.φ + P.θ₀ * P.μ * P.r)]
    set S := P.K / P.r * (P.r - P.σ - P.β * L) with hS
    have hS0 : 0 < S := mul_pos (div_pos hK hr) (by linarith)
    set Q := P.r * (P.h * P.E + P.β * L) + P.σ * (P.σ + P.β * L) with hQ
    have hQ0 : 0 < Q := by positivity
    set C := S * (P.r * (P.h * P.E + P.β * L)) / Q with hC
    set M := S * (P.σ * (P.σ + P.β * L)) / Q with hM
    have hCM : C + M = S := by
      rw [hC, hM, ← add_div, ← mul_add, ← hQ]
      field_simp
    have hcrowd : 1 - S / P.K = (P.σ + P.β * L) / P.r := by
      rw [hS]
      field_simp
      ring
    have hlocust : P.ξ * P.β * S = P.φ * P.γ * (P.θ / P.θ₀ * L) + P.μ * L := by
      rw [hS, hL, hD]
      field_simp
      ring
    have c0 : P.r * C * (1 - (C + M) / P.K) - P.σ * C - P.β * C * L = 0 := by
      rw [hCM, hcrowd]
      field_simp
      ring
    have c1 : P.σ * C * (1 - (C + M) / P.K) - P.h * P.E * M - P.β * M * L = 0 := by
      rw [hCM, hcrowd, hC, hM]
      field_simp
      ring
    have c2 : P.ξ * P.β * (M + C) * L - P.φ * P.γ * (P.θ / P.θ₀ * L) * L - P.μ * L ^ 2 = 0 := by
      rw [add_comm M C, hCM]
      linear_combination L * hlocust
    have c3 : P.θ * L - P.θ₀ * (P.θ / P.θ₀ * L) = 0 := by
      field_simp
      ring
    refine ⟨C, M, by positivity, by positivity, hL0, hCM, ?_⟩
    funext i
    fin_cases i
    · simpa [field_apply] using c0
    · simpa [field_apply] using c1
    · simpa [field_apply] using c2
    · simpa [field_apply] using c3

/-- **The trivial and the locust-free equilibria are unstable.** Let $C$, $M$, $L$ and $P$ be the
premature crop, mature crop, locust and pesticide levels, evolving by
$\dot C = rC(1 - (C + M)/K) - \sigma C - \beta CL$,
$\dot M = \sigma C(1 - (C + M)/K) - hEM - \beta ML$,
$\dot L = \xi\beta(M + C)L - \varphi\gamma PL - \mu L^2$ and $\dot P = \theta L - \theta_0 P$,
with positive crop growth rate $r$, carrying capacity $K$, maturation rate $\sigma < r$, harvest
rate $hE$ (the product of $h$ and $E$), consumption rate $\beta$, conversion efficiency $\xi$,
locust self-limitation $\mu$, pesticide kill coefficient $\varphi\gamma$, spray rate $\theta$ and
pesticide depletion rate $\theta_0$. The Jacobian of the right-hand side at $E_0 = (0, 0, 0, 0)$
has the eigenvalue $r - \sigma > 0$, and at the locust-free equilibrium $E_1 = (C_1, M_1, 0, 0)$,
with $C_1 = hEK(r-\sigma)/(hEr + \sigma^2)$ and $M_1 = K\sigma^2(r-\sigma)/(r(hEr + \sigma^2))$,
it has, in the locust direction, the eigenvalue $\xi\beta K(r - \sigma)/r > 0$, which the page
reads as locust invasion. Both equilibria are unstable: for some $\varepsilon > 0$, arbitrarily
close to the equilibrium there are initial states from which a solution reaches distance at least
$\varepsilon$ from it in finite time. This reading of instability, the one of Lyapunov's indirect
method on main, is introduced here.

Source: derived here from the repository page [Equilibria and locust invasion in the
crop–locust–pesticide model](https://github.com/facebookresearch/atlas-lean/blob/c9d567d5bb8fe078e5c2518fac2f20294e517544/graph/roadmap/Biology/population-dynamics/lotka-volterra-predator-prey-model/interacting-species/crop-locust-pesticide-model/equilibria-and-locust-invasion-in-the-crop-locust-pesticide-model.md),
which credits [Mamo DK, Bedane DS, *Modelling the effect of desert locust infestation on crop
production with intervention measures* (Section 2, Eq. (1); Section 3, Eqs. (3)–(11) and
Theorems 1–3)][mamo2021modelling] (not read; unverified). -/
theorem unstable (P : Params) :
    ((∃ A : Matrix (Fin 4) (Fin 4) ℝ,
        HasFDerivAt (field P.r ⟨P.K, P.K_pos⟩ P.σ P.h P.E P.β P.ξ P.μ P.φ P.γ P.θ P.θ₀)
          (LinearMap.toContinuousLinearMap (Matrix.toLin' A)) 0 ∧
        ((P.r - P.σ : ℝ) : ℂ) ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ))) ∧
      ∃ ε > 0, ∀ δ > 0, ∃ x₀ : Fin 4 → ℝ, ‖x₀‖ < δ ∧ ∃ T : ℝ, 0 ≤ T ∧
        ∃ x : ℝ → Fin 4 → ℝ, x 0 = x₀ ∧
          (∀ t ∈ Set.Icc 0 T, HasDerivAt x
            (field P.r ⟨P.K, P.K_pos⟩ P.σ P.h P.E P.β P.ξ P.μ P.φ P.γ P.θ P.θ₀ (x t)) t) ∧
          ε ≤ ‖x T‖) ∧
    ((∃ A : Matrix (Fin 4) (Fin 4) ℝ,
        HasFDerivAt (field P.r ⟨P.K, P.K_pos⟩ P.σ P.h P.E P.β P.ξ P.μ P.φ P.γ P.θ P.θ₀)
          (LinearMap.toContinuousLinearMap (Matrix.toLin' A))
          ![P.h * P.E * P.K * (P.r - P.σ) / (P.h * P.E * P.r + P.σ ^ 2),
            P.K * P.σ ^ 2 * (P.r - P.σ) / (P.r * (P.h * P.E * P.r + P.σ ^ 2)), 0, 0] ∧
        ((P.ξ * P.β * P.K * (P.r - P.σ) / P.r : ℝ) : ℂ) ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ))) ∧
      ∃ ε > 0, ∀ δ > 0, ∃ x₀ : Fin 4 → ℝ,
        ‖x₀ - ![P.h * P.E * P.K * (P.r - P.σ) / (P.h * P.E * P.r + P.σ ^ 2),
          P.K * P.σ ^ 2 * (P.r - P.σ) / (P.r * (P.h * P.E * P.r + P.σ ^ 2)), 0, 0]‖ < δ ∧
        ∃ T : ℝ, 0 ≤ T ∧ ∃ x : ℝ → Fin 4 → ℝ, x 0 = x₀ ∧
          (∀ t ∈ Set.Icc 0 T, HasDerivAt x
            (field P.r ⟨P.K, P.K_pos⟩ P.σ P.h P.E P.β P.ξ P.μ P.φ P.γ P.θ P.θ₀ (x t)) t) ∧
          ε ≤ ‖x T - ![P.h * P.E * P.K * (P.r - P.σ) / (P.h * P.E * P.r + P.σ ^ 2),
            P.K * P.σ ^ 2 * (P.r - P.σ) / (P.r * (P.h * P.E * P.r + P.σ ^ 2)), 0, 0]‖) := by
  have hr := P.r_pos
  have hK := P.K_pos
  have hσ := P.σ_pos
  have hh := P.h_pos
  have hE := P.E_pos
  have hβ := P.β_pos
  have hξ := P.ξ_pos
  have hrσ := sub_pos.2 P.σ_lt_r
  have hden : 0 < P.h * P.E * P.r + P.σ ^ 2 := by positivity
  obtain ⟨h0, h1, -⟩ := equilibria P
  have hC1 := contDiff_field P.r ⟨P.K, P.K_pos⟩ P.σ P.h P.E P.β P.ξ P.μ P.φ P.γ P.θ P.θ₀
  -- the trivial equilibrium
  have hA0 : ∀ j, jac P.r ⟨P.K, P.K_pos⟩ P.σ P.h P.E P.β P.ξ P.μ P.φ P.γ P.θ P.θ₀ 0 0 j =
      if j = 0 then P.r - P.σ else 0 := by
    intro j
    fin_cases j <;> simp [jac]
  have hspec0 := mem_spectrum_of_row 0 hA0
  have hD0 := hasFDerivAt_field P.r ⟨P.K, P.K_pos⟩ P.σ P.h P.E P.β P.ξ P.μ P.φ P.γ P.θ P.θ₀ 0
  -- the locust-free equilibrium
  have hA1 : ∀ j, jac P.r ⟨P.K, P.K_pos⟩ P.σ P.h P.E P.β P.ξ P.μ P.φ P.γ P.θ P.θ₀
      ![P.h * P.E * P.K * (P.r - P.σ) / (P.h * P.E * P.r + P.σ ^ 2),
        P.K * P.σ ^ 2 * (P.r - P.σ) / (P.r * (P.h * P.E * P.r + P.σ ^ 2)), 0, 0] 2 j =
      if j = 2 then P.ξ * P.β * P.K * (P.r - P.σ) / P.r else 0 := by
    intro j
    fin_cases j <;> simp [jac]
    field_simp
    ring
  have hspec1 := mem_spectrum_of_row 2 hA1
  have hD1 := hasFDerivAt_field P.r ⟨P.K, P.K_pos⟩ P.σ P.h P.E P.β P.ξ P.μ P.φ P.γ P.θ P.θ₀
    ![P.h * P.E * P.K * (P.r - P.σ) / (P.h * P.E * P.r + P.σ ^ 2),
      P.K * P.σ ^ 2 * (P.r - P.σ) / (P.r * (P.h * P.E * P.r + P.σ ^ 2)), 0, 0]
  refine ⟨⟨⟨_, hD0, hspec0⟩, ?_⟩, ⟨_, hD1, hspec1⟩, ?_⟩
  · obtain ⟨ε, hε, hesc⟩ :=
      MathlibExt.Analysis.ODE.LinearizedInstability.exists_unstable_of_hasFDerivAt
        h0 hC1 hD0 ⟨_, hspec0, by simpa using hrσ⟩
    refine ⟨ε, hε, fun δ hδ => ?_⟩
    obtain ⟨x₀, hx₀, T, hT, x, hx0, hx, hεT⟩ := hesc δ hδ
    exact ⟨x₀, by simpa using hx₀, T, hT, x, hx0, hx, by simpa using hεT⟩
  · exact MathlibExt.Analysis.ODE.LinearizedInstability.exists_unstable_of_hasFDerivAt
      h1 hC1 hD1 ⟨_, hspec1, by simp only [Complex.ofReal_re]; positivity⟩

end Domains.Biology.PopulationDynamics.CropLocustPesticide

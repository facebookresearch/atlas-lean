/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import MathlibExt.Analysis.ODE.DiscreteDelay

/-!
# Delayed SEIR dynamics with limited health-care capacity

Only susceptible and infectious numbers enter the reduced equations. The rate `δ` of removal
from the exposed to the recovered class therefore does not enter these parameters. Capacity `c`
is a separate argument so that one can compare the same population at different levels of care.

`Params.R₀_eq_nextGeneration` relates the threshold to the one-dimensional next-generation
matrix. `Params.isSolution_diseaseFree` and `Params.endemic_iff` describe the equilibria;
`Params.strictAntiOn_R₀_iff` gives the exact criterion for a decrease with capacity.

## References

* [S. Çakan, *Dynamic analysis of a mathematical model with health care capacity for COVID-19
  pandemic* (§§2.1–2.4, (6), (8))][cakan2020capacity] (not read; unverified).
-/

@[expose] public section

noncomputable section

open Set MathlibExt.Analysis.ODE.DiscreteDelay
open MathlibExt.Biology.Epidemiology.NextGenerationMatrix

namespace Domains.Biology.Epidemiology.DelayedSEIRCapacity

/-- Parameters of the reduced delayed SEIR system. Recruitment, natural mortality, transmission
and progression are positive; the delay and both components of each care-dependent rate are
nonnegative. -/
structure Params where
  /-- Recruitment rate. -/
  b : ℝ
  /-- Natural mortality rate. -/
  d : ℝ
  /-- Transmission coefficient. -/
  β : ℝ
  /-- Progression factor. -/
  γ : ℝ
  /-- Latent period. -/
  τ : ℝ
  /-- Recovery rate without care. -/
  α₁ : ℝ
  /-- Increase in recovery rate at full capacity. -/
  α₂ : ℝ
  /-- Disease mortality rate at full capacity. -/
  μ₁ : ℝ
  /-- Excess disease mortality rate without care. -/
  μ₂ : ℝ
  b_pos : 0 < b
  d_pos : 0 < d
  β_pos : 0 < β
  γ_pos : 0 < γ
  τ_nonneg : 0 ≤ τ
  α₁_nonneg : 0 ≤ α₁
  α₂_nonneg : 0 ≤ α₂
  μ₁_nonneg : 0 ≤ μ₁
  μ₂_nonneg : 0 ≤ μ₂

namespace Params

variable (p : Params) {c : ℝ}

/-- Total rate of exit from the infectious class at capacity `c`: disease mortality plus
recovery plus natural mortality. -/
def K (c : ℝ) : ℝ := p.μ₁ + p.μ₂ * (1 - c) + p.α₁ + p.α₂ * c + p.d

/-- Coefficient of delayed incidence, including survival through the latent period. -/
def k : ℝ := p.γ * p.β * Real.exp (-p.d * p.τ)

/-- Basic reproduction number `b β γ exp(-d τ) / (d K(c))` for the delayed SEIR system.

Source: [S. Çakan, *Dynamic analysis of a mathematical model with health care capacity for
COVID-19 pandemic* (Eq. (8))][cakan2020capacity] (not read; unverified). -/
def R₀ (c : ℝ) : ℝ := p.b * p.k / (p.d * p.K c)

/-- Right-hand side of the reduced SEIR equations for current state `x = (S, I)` and state
`y` one latent period earlier. Only entry into the infectious class uses the delayed state.

Source: [S. Çakan, *Dynamic analysis of a mathematical model with health care capacity for
COVID-19 pandemic* (system (6))][cakan2020capacity] (not read; unverified). -/
def field (c : ℝ) (x y : ℝ × ℝ) : ℝ × ℝ :=
  (p.b - p.β * x.1 * x.2 - p.d * x.1, p.k * y.1 * y.2 - p.K c * x.2)

/-- A solution with nonnegative continuous history on `[-τ, 0]`, continuous on `[-τ, ∞)`
and with right derivative `field c (x t) (x (t - τ))` at every `t ≥ 0`. -/
def IsSolution (c : ℝ) (x : ℝ → ℝ × ℝ) : Prop :=
  ∃ φ : ℝ → ℝ × ℝ, (∀ s ∈ Icc (-p.τ) 0, 0 ≤ φ s) ∧
    IsDelaySolution (fun _ z y => p.field c z (y ())) (fun _ : Unit => p.τ) p.τ φ x

theorem K_pos (hc : c ∈ Icc (0 : ℝ) 1) : 0 < p.K c := by
  exact add_pos_of_nonneg_of_pos (add_nonneg (add_nonneg (add_nonneg p.μ₁_nonneg
    (mul_nonneg p.μ₂_nonneg (sub_nonneg.mpr hc.2))) p.α₁_nonneg)
    (mul_nonneg p.α₂_nonneg hc.1)) p.d_pos

theorem k_pos : 0 < p.k := mul_pos (mul_pos p.γ_pos p.β_pos) (Real.exp_pos _)

/-- At `0 ≤ c ≤ 1`, the reproduction number equals the spectral radius of the next-generation
matrix for the single infected variable `I`, with new-infection coefficient `k b / d` and
transfer coefficient `K(c)`. -/
theorem R₀_eq_nextGeneration (hc : c ∈ Icc (0 : ℝ) 1) :
    p.R₀ c = R0 ((p.k * (p.b / p.d)) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (p.K c • 1) := by
  rw [R0_smul_one_of_nonneg (mul_pos p.k_pos (div_pos p.b_pos p.d_pos)).le (p.K_pos hc),
    R₀, ← mul_div_assoc, mul_comm p.k p.b, div_div]

/-- A constant path solves the reduced delay system iff its value is nonnegative and the
field vanishes with both the current and delayed argument set to that value. -/
theorem isSolution_const_iff (c : ℝ) (x : ℝ × ℝ) :
    p.IsSolution c (fun _ => x) ↔ 0 ≤ x ∧ p.field c x x = 0 := by
  constructor
  · rintro ⟨φ, hφ, sol⟩
    have h₀ : (0 : ℝ) ∈ Icc (-p.τ) 0 := ⟨neg_nonpos.mpr p.τ_nonneg, le_rfl⟩
    have hd := (sol.hasDerivWithinAt 0 le_rfl).derivWithin (uniqueDiffWithinAt_Ici 0)
    exact ⟨(hφ 0 h₀).trans_eq (sol.eqOn_history h₀).symm,
      hd.symm.trans ((hasDerivWithinAt_const (0 : ℝ) (Ici 0) x).derivWithin
        (uniqueDiffWithinAt_Ici 0))⟩
  · rintro ⟨hx, he⟩
    refine ⟨fun _ => x, fun _ _ => hx, fun _ _ => rfl, continuousOn_const, fun t _ => ?_⟩
    rw [he]
    exact hasDerivWithinAt_const t (Ici t) x

/-- The constant path `(b / d, 0)` solves the delayed SEIR system at every capacity. -/
theorem isSolution_diseaseFree (c : ℝ) : p.IsSolution c (fun _ => (p.b / p.d, 0)) := by
  refine (p.isSolution_const_iff c _).mpr ⟨⟨(div_pos p.b_pos p.d_pos).le, le_rfl⟩, ?_⟩
  simp [field, mul_div_cancel₀ _ p.d_pos.ne', Prod.mk_eq_zero]

/-- **Endemic equilibrium of the delayed SEIR system.** At `0 ≤ c ≤ 1` a pair `(S,I)` is a
positive equilibrium (both coordinates positive and the constant-state field zero) exactly
when `R₀(c) > 1` and the pair is `(b / (d R₀(c)), (d / β) (R₀(c) - 1))`.

Source: [S. Çakan, *Dynamic analysis of a mathematical model with health care capacity for
COVID-19 pandemic* (§§2.1–2.4, endemic equilibrium)][cakan2020capacity] (not read; unverified). -/
theorem endemic_iff (hc : c ∈ Icc (0 : ℝ) 1) (S I : ℝ) :
    (0 < S ∧ 0 < I ∧ p.field c (S, I) (S, I) = 0) ↔
      1 < p.R₀ c ∧ S = p.b / (p.d * p.R₀ c) ∧ I = p.d / p.β * (p.R₀ c - 1) := by
  have hK := p.K_pos hc
  have hR : 0 < p.R₀ c := div_pos (mul_pos p.b_pos p.k_pos) (mul_pos p.d_pos hK)
  have hS : S = p.b / (p.d * p.R₀ c) ↔ p.k * S = p.K c := by
    rw [eq_div_iff (mul_pos p.d_pos hR).ne', R₀]
    have hb := p.b_pos
    have hd := p.d_pos
    field_simp
  have hI : I = p.d / p.β * (p.R₀ c - 1) ↔ I * p.β = p.d * (p.R₀ c - 1) := by
    rw [div_mul_eq_mul_div, eq_div_iff p.β_pos.ne']
  simp only [field, Prod.zero_eq_mk, Prod.mk.injEq]
  constructor
  · rintro ⟨hSp, hIp, h₁, h₂⟩
    have hs := hS.mpr (mul_right_cancel₀ hIp.ne' (sub_eq_zero.mp h₂))
    have hb := (eq_div_iff (mul_pos p.d_pos hR).ne').mp hs
    have hi : I = p.d / p.β * (p.R₀ c - 1) := by
      apply hI.mpr
      apply mul_left_cancel₀ hSp.ne'
      linear_combination -h₁ - hb
    rw [hi, mul_pos_iff_of_pos_left (div_pos p.d_pos p.β_pos), sub_pos] at hIp
    exact ⟨hIp, hs, hi⟩
  · rintro ⟨hr, hs, hi⟩
    have hb := (eq_div_iff (mul_pos p.d_pos hR).ne').mp hs
    refine ⟨hs.symm ▸ div_pos p.b_pos (mul_pos p.d_pos hR),
      hi.symm ▸ mul_pos (div_pos p.d_pos p.β_pos) (sub_pos.mpr hr), ?_, ?_⟩
    · linear_combination -hb - S * (hI.mp hi)
    · rw [hS.mp hs, sub_self]

/-- **Effect of care on transmission.** The reproduction number is strictly decreasing on the
closed capacity interval `[0,1]` iff the recovery gain exceeds the mortality reduction.

Source: derived here from the affine dependence of `K` on capacity. -/
theorem strictAntiOn_R₀_iff : StrictAntiOn p.R₀ (Icc 0 1) ↔ p.μ₂ < p.α₂ := by
  have hcmp {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
      p.R₀ y < p.R₀ x ↔ p.K x < p.K y := by
    rw [R₀, R₀, div_lt_div_iff_of_pos_left (mul_pos p.b_pos p.k_pos)
      (mul_pos p.d_pos (p.K_pos hy)) (mul_pos p.d_pos (p.K_pos hx)),
      mul_lt_mul_iff_right₀ p.d_pos]
  constructor
  · intro h
    have h₀ : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
    have h₁ : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
    have hK := (hcmp h₀ h₁).mp (h h₀ h₁ zero_lt_one)
    unfold K at hK
    linarith
  · intro h x hx y hy hxy
    apply (hcmp hx hy).mpr
    unfold K
    linarith [mul_pos (sub_pos.mpr h) (sub_pos.mpr hxy)]

end Params

end Domains.Biology.Epidemiology.DelayedSEIRCapacity

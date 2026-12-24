/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import MathlibExt.Analysis.ODE.SteadyCableTransfer

/-!
# Seasonally forced SIRS model with vital dynamics

The SIRS structure that Lang's review of respiratory syncytial virus models takes from Weber,
Weber and Milligan (2001) follows the numbers `S`, `I` and `R` of susceptible, infectious and
recovered individuals in a population of constant size `N > 0`. Births enter `S` at rate `μ N`,
every compartment dies at per-capita rate `μ > 0`, infectious individuals recover at rate `ν > 0`,
immunity wanes at rate `γ ≥ 0`, and transmission is mass action with the one-year periodic rate
`β(t) = b₀ (1 + b₁ cos (2π t - φ))`, `b₀ > 0`, `0 ≤ b₁ < 1`:

  `Ṡ = μ N - β(t) S I / N - μ S + γ R`, `İ = β(t) S I / N - (ν + μ) I`,
  `Ṙ = ν I - (γ + μ) R`.

## Main declarations

* `Params`, `Params.beta`, `Params.field`, `Params.IsSolution`: the model.
* `Params.IsSolution.total_eq`: a solution that starts with `S + I + R = N` keeps it.
* `Params.field_diseaseFree`: the disease-free state `(N, 0, 0)` is an equilibrium.
* `Params.endemic_unique`: without forcing (`b₁ = 0`) and with `𝓡₀ = b₀ / (ν + μ) > 1`, the
  endemic equilibrium `Params.endemic` is the unique equilibrium with `I > 0`.

## References

* J. C. Lang, "Use of mathematical modelling to assess respiratory syncytial virus epidemiology
  and interventions: a literature review", J. Math. Biol. 84 (2022), 26,
  https://doi.org/10.1007/s00285-021-01706-y, Section "RSV disease state structure", Eq. (1)
  and Fig. 2, after A. Weber, M. Weber and P. Milligan, "Modeling epidemics caused by
  respiratory syncytial virus (RSV)", Math. Biosci. 172 (2001) 95–113,
  https://doi.org/10.1016/S0025-5564(01)00066-9.

The source describes the model in words and by its transmission rate, Eq. (1); the equations
above, the conservation of `N` and the equilibria are derived here from that description.
-/

@[expose] public section

namespace Domains.Biology.Epidemiology.SeasonalSIRS

open Real Set

/-- Parameters of the seasonally forced SIRS model with vital dynamics: the population size
`N > 0`, the per-capita birth and death rate `μ > 0` (`mu`), the recovery rate `ν > 0` (`nu`),
the rate `γ ≥ 0` (`gamma`) at which immunity wanes, and the transmission parameters: the mean
rate `b₀ > 0`, the relative amplitude `0 ≤ b₁ < 1` and the phase `φ` (`phi`). -/
structure Params where
  /-- Population size `N`. -/
  N : ℝ
  /-- Per-capita birth and death rate `μ`. -/
  mu : ℝ
  /-- Recovery rate `ν`. -/
  nu : ℝ
  /-- Rate `γ` at which immunity wanes. -/
  gamma : ℝ
  /-- Mean transmission rate `b₀`. -/
  b0 : ℝ
  /-- Relative amplitude `b₁` of the seasonal forcing. -/
  b1 : ℝ
  /-- Phase `φ` of the seasonal forcing. -/
  phi : ℝ
  /-- The population size is positive. -/
  N_pos : 0 < N
  /-- The birth and death rate is positive. -/
  mu_pos : 0 < mu
  /-- The recovery rate is positive. -/
  nu_pos : 0 < nu
  /-- The waning rate is nonnegative. -/
  gamma_nonneg : 0 ≤ gamma
  /-- The mean transmission rate is positive. -/
  b0_pos : 0 < b0
  /-- The relative amplitude is nonnegative. -/
  b1_nonneg : 0 ≤ b1
  /-- The relative amplitude is less than `1`. -/
  b1_lt_one : b1 < 1

namespace Params

variable (P : Params)

/-- The transmission rate `β(t) = b₀ (1 + b₁ cos (2π t - φ))`, with time `t` in years. -/
noncomputable def beta (t : ℝ) : ℝ :=
  P.b0 * (1 + P.b1 * Real.cos (2 * π * t - P.phi))

/-- The right-hand side of the model at time `t` and state `x = (S, I, R)`:
`(μ N - β(t) S I / N - μ S + γ R, β(t) S I / N - (ν + μ) I, ν I - (γ + μ) R)`. The force of
infection divides by the parameter `N`, not by `S + I + R`. -/
noncomputable def field (t : ℝ) (x : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (P.mu * P.N - P.beta t * x.1 * x.2.1 / P.N - P.mu * x.1 + P.gamma * x.2.2,
    P.beta t * x.1 * x.2.1 / P.N - (P.nu + P.mu) * x.2.1,
    P.nu * x.2.1 - (P.gamma + P.mu) * x.2.2)

/-- `x = (S, I, R)` is a solution of the seasonally forced SIRS model on `[0, ∞)`: at every
`t ≥ 0` it has derivative `field t (x t)` within `[0, ∞)`, which is one-sided at `t = 0`. The
model is meant for nonnegative `S`, `I`, `R`; the definition itself imposes no sign condition.

Source: J. C. Lang, J. Math. Biol. 84 (2022), 26, Section "RSV disease state structure", Eq. (1)
and Fig. 2 (the SIRS structure of Weber, Weber and Milligan, 2001). -/
def IsSolution (x : ℝ → ℝ × ℝ × ℝ) : Prop :=
  ∀ t, 0 ≤ t → HasDerivWithinAt x (P.field t (x t)) (Ici 0) t

/-- The basic reproduction number `𝓡₀ = b₀ / (ν + μ)`. -/
noncomputable def R0 : ℝ :=
  P.b0 / (P.nu + P.mu)

/-- The disease-free state `(N, 0, 0)`. -/
def diseaseFree : ℝ × ℝ × ℝ :=
  (P.N, 0, 0)

/-- The endemic state `(S*, I*, R*)` with `S* = N / 𝓡₀`,
`I* = N (1 - 1 / 𝓡₀) (γ + μ) / (ν + γ + μ)` and `R* = ν I* / (γ + μ)`. -/
noncomputable def endemic : ℝ × ℝ × ℝ :=
  (P.N / P.R0,
    P.N * (1 - 1 / P.R0) * (P.gamma + P.mu) / (P.nu + P.gamma + P.mu),
    P.nu / (P.gamma + P.mu) *
      (P.N * (1 - 1 / P.R0) * (P.gamma + P.mu) / (P.nu + P.gamma + P.mu)))

/-- The total `S + I + R` of the right-hand side is `μ N - μ (S + I + R)`. -/
lemma field_total (t : ℝ) (x : ℝ × ℝ × ℝ) :
    (P.field t x).1 + (P.field t x).2.1 + (P.field t x).2.2 =
      P.mu * P.N - P.mu * (x.1 + x.2.1 + x.2.2) := by
  simp only [field]
  ring

/-- **The population size stays `N`.** If `x = (S, I, R)` solves the seasonally forced SIRS model
on `[0, ∞)` and `S(0) + I(0) + R(0) = N`, then `S(t) + I(t) + R(t) = N` for every `t ≥ 0`.

The source states that the total population is constant (J. C. Lang, J. Math. Biol. 84 (2022),
26, Fig. 2); the proof is derived here. -/
theorem IsSolution.total_eq {P : Params} {x : ℝ → ℝ × ℝ × ℝ} (hx : P.IsSolution x)
    (h0 : (x 0).1 + (x 0).2.1 + (x 0).2.2 = P.N) :
    ∀ t, 0 ≤ t → (x t).1 + (x t).2.1 + (x t).2.2 = P.N := by
  -- The total is the image of `x` under a continuous linear map.
  let L : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
    ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
      (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have hL : ∀ p : ℝ × ℝ × ℝ, L p = p.1 + p.2.1 + p.2.2 := fun p => rfl
  -- `g t = exp (μ t) (S + I + R - N)` has zero derivative within `[0, ∞)`.
  let g : ℝ → ℝ := fun t => Real.exp (P.mu * t) * (L (x t) - P.N)
  have hg : ∀ t, 0 ≤ t → HasDerivWithinAt g 0 (Ici 0) t := by
    intro t ht
    have hLx : HasDerivWithinAt (fun s => L (x s)) (L (P.field t (x t))) (Ici 0) t :=
      L.hasFDerivAt.comp_hasDerivWithinAt t (hx t ht)
    have hexp : HasDerivWithinAt (fun s => Real.exp (P.mu * s))
        (Real.exp (P.mu * t) * P.mu) (Ici 0) t := by
      have := ((hasDerivAt_id t).const_mul P.mu).exp
      simpa using this.hasDerivWithinAt
    have hprod := hexp.mul (hLx.sub_const P.N)
    convert hprod using 1
    rw [hL (x t), hL (P.field t (x t)), field_total]
    ring
  intro t ht
  have hconst := MathlibExt.Biology.Biophysics.MembraneCable.eq_of_hasDerivWithinAt_zero
    (f := g) (a := 0) (b := t)
    (fun s hs => (hg s hs.1).mono Icc_subset_Ici_self) t ⟨ht, le_rfl⟩
  have hg0 : g 0 = 0 := by
    simp only [g, mul_zero, Real.exp_zero, hL, h0, sub_self]
  have hgt : g t = 0 := hconst.trans hg0
  have hpos : Real.exp (P.mu * t) ≠ 0 := (Real.exp_pos _).ne'
  have : L (x t) - P.N = 0 := by
    simpa [g, hpos] using hgt
  rw [← hL]
  linarith

/-- **The disease-free state is an equilibrium.** At every time `t`, the right-hand side of the
model vanishes at `(N, 0, 0)`; in particular this holds in the unforced case `b₁ = 0`. Derived
here from the model of J. C. Lang, J. Math. Biol. 84 (2022), 26. -/
theorem field_diseaseFree (t : ℝ) : P.field t P.diseaseFree = 0 := by
  simp only [field, diseaseFree]
  ext <;> simp

/-- **The unique endemic equilibrium of the unforced model.** Without seasonal forcing
(`b₁ = 0`, so `β ≡ b₀`) and with `𝓡₀ = b₀ / (ν + μ) > 1`, the state `(S*, I*, R*)` with
`S* = N / 𝓡₀`, `I* = N (1 - 1 / 𝓡₀) (γ + μ) / (ν + γ + μ)` and `R* = ν I* / (γ + μ)` has
`S*, I*, R* > 0` and is an equilibrium (the right-hand side vanishes there at every time), and
every equilibrium `(S, I, R)` with `I > 0` is this state. Derived here from the model of
J. C. Lang, J. Math. Biol. 84 (2022), 26. -/
theorem endemic_unique (hb1 : P.b1 = 0) (hR0 : 1 < P.R0) :
    (0 < P.endemic.1 ∧ 0 < P.endemic.2.1 ∧ 0 < P.endemic.2.2) ∧
      (∀ t, P.field t P.endemic = 0) ∧
      ∀ e : ℝ × ℝ × ℝ, (∀ t, P.field t e = 0) → 0 < e.2.1 → e = P.endemic := by
  have hN := P.N_pos
  have hmu := P.mu_pos
  have hnu := P.nu_pos
  have hga := P.gamma_nonneg
  have hb0 := P.b0_pos
  have hbeta : ∀ t, P.beta t = P.b0 := fun t => by simp [beta, hb1]
  have hnm : 0 < P.nu + P.mu := by linarith
  have hgm : 0 < P.gamma + P.mu := by linarith
  have hngm : 0 < P.nu + P.gamma + P.mu := by linarith
  have hR0pos : 0 < P.R0 := lt_trans one_pos hR0
  have hinv : 1 / P.R0 < 1 := by
    rw [div_lt_one hR0pos]; exact hR0
  have hI : 0 < P.N * (1 - 1 / P.R0) * (P.gamma + P.mu) / (P.nu + P.gamma + P.mu) := by
    apply div_pos _ hngm
    apply mul_pos (mul_pos hN (by linarith)) hgm
  have hR0def : P.R0 = P.b0 / (P.nu + P.mu) := rfl
  refine ⟨⟨div_pos hN hR0pos, hI, mul_pos (div_pos hnu hgm) hI⟩, ?_, ?_⟩
  · intro t
    simp only [field, endemic, hbeta, hR0def]
    ext <;> simp <;> field_simp <;> ring
  · rintro ⟨S, I, R⟩ he hIpos
    have h1 := congrArg Prod.fst (he 0)
    have h2 := congrArg (fun p => p.2.1) (he 0)
    have h3 := congrArg (fun p => p.2.2) (he 0)
    simp only [field, hbeta, Prod.fst_zero, Prod.snd_zero] at h1 h2 h3
    -- The infectious equation with `I > 0` fixes `S`.
    have hS : S = P.N * (P.nu + P.mu) / P.b0 := by
      have : I * (P.b0 * S / P.N - (P.nu + P.mu)) = 0 := by
        rw [← h2]; ring
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hIpos.ne'
      · field_simp at h ⊢
        linarith
    -- The recovered equation fixes `R` in terms of `I`.
    have hR : R = P.nu / (P.gamma + P.mu) * I := by
      field_simp
      linarith
    -- Adding the three equations gives `S + I + R = N`.
    have htot : S + I + R = P.N := by
      have := field_total P 0 (S, I, R)
      simp only [field, hbeta] at this
      rw [h1, h2, h3] at this
      have hmu' : P.mu ≠ 0 := hmu.ne'
      have : P.mu * (P.N - (S + I + R)) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hmu'
      · linarith
    have hIval : I = P.N * (1 - 1 / P.R0) * (P.gamma + P.mu) / (P.nu + P.gamma + P.mu) := by
      rw [hR0def]
      rw [hS, hR] at htot
      field_simp at htot ⊢
      nlinarith [htot]
    simp only [endemic, Prod.mk.injEq]
    refine ⟨?_, hIval, ?_⟩
    · rw [hS, hR0def]; field_simp
    · rw [hR, hIval]

end Params

end Domains.Biology.Epidemiology.SeasonalSIRS

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.TwoPatchPredationDispersal
import Domains.Biology.Biophysics.HodgkinHuxleyCurrent
import MathlibExt.Analysis.ODE.LinearizedInstability
import MathlibExt.Analysis.ODE.LinearizedStability
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Tactic

/-!
# The interior equilibrium of the two-patch predation-driven dispersal model

For the two-patch Rosenzweig–MacArthur model with predation-driven dispersal of
`Domains.Biology.Ecology.TwoPatchPredationDispersal`, let both predators have the death rate $d$,
let $\mu_i = d / (a_i - d)$ and $\nu_i = r_i (K_i - \mu_i)(1 + \mu_i) / (a_i K_i)$ with $r_1 = 1$,
$r_2 = r$ and $0 < \mu_i < K_i$ for $i = 1, 2$, and let $E^i = (\mu_1, \nu_1, \mu_2, \nu_2)$.

* `Domains.Biology.Ecology.TwoPatchPredationDispersal.Params.interiorEquilibrium`: for all
  dispersal constants, $E^i$ is an equilibrium with all four densities positive.
* `Domains.Biology.Ecology.TwoPatchPredationDispersal.Params.interiorEquilibrium_stable`: for
  $\rho_1, \rho_2 \ge 0$ and $(K_i - 1) / 2 < \mu_i$ for $i = 1, 2$, $E^i$ is locally
  exponentially stable.
* `Domains.Biology.Ecology.TwoPatchPredationDispersal.Params.interiorEquilibrium_unstable`: for
  all dispersal constants, if
  $\mu_1 (K_1 a_1 - a_1 - K_1 d - d) / (a_1 K_1) + r \mu_2 (K_2 a_2 - a_2 - K_2 d - d) / (a_2 K_2)$
  is positive, then from initial states arbitrarily close to $E^i$ solutions reach a fixed
  distance from $E^i$.
* `Domains.Biology.Ecology.TwoPatchPredationDispersal.Params.interiorEquilibrium_stable_balanced`:
  if that sum is negative, $E^i$ is locally exponentially stable for the dispersal constants
  $\rho_i = R \mu_i (1 + \mu_i)$, for every sufficiently large $R$.
-/

public section

open Filter Set Topology Metric

namespace Domains.Biology.Ecology.TwoPatchPredationDispersal

open MathlibExt.Analysis.ODE
open MathlibExt.Biology.Biophysics.HodgkinHuxleyCurrent (quartic hurwitz3 re_neg_of_quartic_eq_zero)

namespace Params

variable {P : Params} {d μ₁ μ₂ ν₁ ν₂ : ℝ}

/-! ### The equilibrium -/

-- For `μ = d / (a - d) > 0` with `d > 0`: `a > d` and `a μ / (1 + μ) = d`.
private theorem response_eq {a d μ : ℝ} (hd : 0 < d) (hμ : μ = d / (a - d)) (h : 0 < μ) :
    0 < a - d ∧ a * μ / (1 + μ) = d := by
  have had : 0 < a - d := by
    rcases lt_trichotomy (a - d) 0 with h' | h' | h'
    · rw [hμ] at h
      exact absurd h (not_lt.2 (div_neg_of_pos_of_neg hd h').le)
    · rw [h', div_zero] at hμ
      linarith
    · exact h'
  refine ⟨had, ?_⟩
  rw [div_eq_iff (by linarith), hμ]
  field_simp
  ring

/-- **Interior equilibrium of the two-patch predation-driven dispersal model with equal death
rates.** For the parameters of the model (prey growth rates $1$ and $r$, predation rates
$a_1, a_2$, carrying capacities $K_1, K_2$ and predator death rates $d_1 = d_2 = d$), let
$\mu_i = d / (a_i - d)$ and $\nu_i = r_i (K_i - \mu_i)(1 + \mu_i) / (a_i K_i)$, where $r_1 = 1$
and $r_2 = r$, and let $0 < \mu_i < K_i$ for $i = 1, 2$. Then for all dispersal constants
$\rho_1, \rho_2$ the point $E^i = (\mu_1, \nu_1, \mu_2, \nu_2)$ is an equilibrium of the model
with all four densities positive.

The page states this for $\rho_1, \rho_2 \ge 0$; the statement here does not require it.

Source: as stated on the repository page
[Stability of the two-patch Rosenzweig–MacArthur model with predation-driven dispersal](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/population-dynamics/evolutionary-games-graphs-and-within-host-models/stochastic-evolutionary-and-interacting-population-models/part-03/predator-dispersal-driven-by-predation-strength/stability-of-the-two-patch-rosenzweig-macarthur-model-with-predation-driven-dispersal.md),
which credits [Y. Kang, S. K. Sasmal and K. Messan, *A two-patch prey-predator model with
dispersal in predators driven by the strength of predation* (Theorem 3.6 (interior equilibrium
and its stability))][kang2015twopatch] (not read; unverified). -/
theorem interiorEquilibrium (hd₁ : P.d₁ = d) (hd₂ : P.d₂ = d) (hμ₁ : μ₁ = d / (P.a₁ - d))
    (hμ₂ : μ₂ = d / (P.a₂ - d)) (hν₁ : ν₁ = (P.K₁ - μ₁) * (1 + μ₁) / (P.a₁ * P.K₁))
    (hν₂ : ν₂ = P.r * (P.K₂ - μ₂) * (1 + μ₂) / (P.a₂ * P.K₂)) (h₁ : 0 < μ₁ ∧ μ₁ < P.K₁)
    (h₂ : 0 < μ₂ ∧ μ₂ < P.K₂) (ρ₁ ρ₂ : ℝ) :
    P.field ρ₁ ρ₂ ![μ₁, ν₁, μ₂, ν₂] = 0 ∧ ∀ i, 0 < ![μ₁, ν₁, μ₂, ν₂] i := by
  have hd : 0 < d := hd₁ ▸ P.d₁_pos
  have hφ₁ := (response_eq hd hμ₁ h₁.1).2
  have hφ₂ := (response_eq hd hμ₂ h₂.1).2
  have ha₁ := P.a₁_pos
  have ha₂ := P.a₂_pos
  have hK₁ := P.K₁_pos
  have hK₂ := P.K₂_pos
  have hr := P.r_pos
  have hν₁0 : 0 < ν₁ := by
    rw [hν₁]
    have : 0 < P.K₁ - μ₁ := by linarith
    have : 0 < 1 + μ₁ := by linarith
    positivity
  have hν₂0 : 0 < ν₂ := by
    rw [hν₂]
    have : 0 < P.K₂ - μ₂ := by linarith
    have : 0 < 1 + μ₂ := by linarith
    positivity
  have e₁ : P.a₁ * μ₁ * ν₁ / (1 + μ₁) = d * ν₁ := by
    rw [← hφ₁]
    ring
  have e₂ : P.a₂ * μ₂ * ν₂ / (1 + μ₂) = d * ν₂ := by
    rw [← hφ₂]
    ring
  refine ⟨?_, fun i => ?_⟩
  · ext i
    fin_cases i
    · change P.field ρ₁ ρ₂ ![μ₁, ν₁, μ₂, ν₂] 0 = 0
      rw [field_apply_zero]
      change μ₁ * (1 - μ₁ / P.K₁) - P.a₁ * μ₁ * ν₁ / (1 + μ₁) = 0
      rw [hν₁]
      have : 0 < 1 + μ₁ := by linarith
      field_simp
      ring
    · change P.field ρ₁ ρ₂ ![μ₁, ν₁, μ₂, ν₂] 1 = 0
      rw [field_apply_one]
      change P.a₁ * μ₁ * ν₁ / (1 + μ₁) - P.d₁ * ν₁ +
        ρ₁ * (P.a₁ * μ₁ * ν₁ / (1 + μ₁) * ν₂ - P.a₂ * μ₂ * ν₂ / (1 + μ₂) * ν₁) = 0
      rw [e₁, e₂, hd₁]
      ring
    · change P.field ρ₁ ρ₂ ![μ₁, ν₁, μ₂, ν₂] 2 = 0
      rw [field_apply_two]
      change P.r * μ₂ * (1 - μ₂ / P.K₂) - P.a₂ * μ₂ * ν₂ / (1 + μ₂) = 0
      rw [hν₂]
      have : 0 < 1 + μ₂ := by linarith
      field_simp
      ring
    · change P.field ρ₁ ρ₂ ![μ₁, ν₁, μ₂, ν₂] 3 = 0
      rw [field_apply_three]
      change P.a₂ * μ₂ * ν₂ / (1 + μ₂) - P.d₂ * ν₂ +
        ρ₂ * (P.a₂ * μ₂ * ν₂ / (1 + μ₂) * ν₁ - P.a₁ * μ₁ * ν₁ / (1 + μ₁) * ν₂) = 0
      rw [e₁, e₂, hd₂]
      ring
  · fin_cases i
    · exact h₁.1
    · exact hν₁0
    · exact h₂.1
    · exact hν₂0

/-! ### The Jacobian matrix at the equilibrium -/

-- The pattern of the Jacobian matrix at `E^i`: `Aᵢ` is the prey self-feedback and
-- `cᵢ = aᵢ νᵢ / (1 + μᵢ)²`.
private def pat (A₁ A₂ d c₁ c₂ ν₁ ν₂ ρ₁ ρ₂ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![A₁, -d, 0, 0; c₁ * (1 + ρ₁ * ν₂), 0, -(ρ₁ * ν₁ * c₂), 0; 0, 0, A₂, -d;
    -(ρ₂ * ν₂ * c₁), 0, c₂ * (1 + ρ₂ * ν₁), 0]

private theorem hasFDerivAt_interior (hd₁ : P.d₁ = d) (hd₂ : P.d₂ = d)
    (hφ₁ : P.a₁ * μ₁ / (1 + μ₁) = d) (hφ₂ : P.a₂ * μ₂ / (1 + μ₂) = d) (h₁ : 0 < μ₁)
    (h₂ : 0 < μ₂) (ρ₁ ρ₂ : ℝ) :
    HasFDerivAt (P.field ρ₁ ρ₂) (LinearMap.toContinuousLinearMap (Matrix.toLin'
      (pat (1 - 2 * μ₁ / P.K₁ - P.a₁ / (1 + μ₁) ^ 2 * ν₁)
        (P.r * (1 - 2 * μ₂ / P.K₂) - P.a₂ / (1 + μ₂) ^ 2 * ν₂) d (P.a₁ / (1 + μ₁) ^ 2 * ν₁)
        (P.a₂ / (1 + μ₂) ^ 2 * ν₂) ν₁ ν₂ ρ₁ ρ₂))) ![μ₁, ν₁, μ₂, ν₂] := by
  convert hasFDerivAt_field ρ₁ ρ₂ (P := P) (z := ![μ₁, ν₁, μ₂, ν₂])
    (by simp; linarith) (by simp; linarith) using 3
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pat, hφ₁, hφ₂, hd₁, hd₂] <;> ring

private theorem det_pat (A₁ A₂ d c₁ c₂ ν₁ ν₂ ρ₁ ρ₂ : ℝ) (μ : ℂ) :
    (algebraMap ℂ (Matrix (Fin 4) (Fin 4) ℂ) μ -
        (pat A₁ A₂ d c₁ c₂ ν₁ ν₂ ρ₁ ρ₂).map (algebraMap ℝ ℂ)).det =
      quartic (-(A₁ + A₂)) (A₁ * A₂ + d * c₁ * (1 + ρ₁ * ν₂) + d * c₂ * (1 + ρ₂ * ν₁))
        (-(A₁ * d * c₂ * (1 + ρ₂ * ν₁) + A₂ * d * c₁ * (1 + ρ₁ * ν₂)))
        (d ^ 2 * c₁ * c₂ * (1 + ρ₁ * ν₂ + ρ₂ * ν₁)) μ := by
  have hM : algebraMap ℂ (Matrix (Fin 4) (Fin 4) ℂ) μ -
      (pat A₁ A₂ d c₁ c₂ ν₁ ν₂ ρ₁ ρ₂).map (algebraMap ℝ ℂ) =
      !![μ - A₁, (d : ℂ), 0, 0; -((c₁ : ℂ) * (1 + ρ₁ * ν₂)), μ, (ρ₁ : ℂ) * ν₁ * c₂, 0;
        0, 0, μ - A₂, (d : ℂ); (ρ₂ : ℂ) * ν₂ * c₁, 0, -((c₂ : ℂ) * (1 + ρ₂ * ν₁)), μ] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pat, Matrix.algebraMap_matrix_apply]
  rw [hM, Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, Fin.succAbove, quartic]
  ring

-- Routh–Hurwitz for the pattern.
private theorem isHurwitz_pat {A₁ A₂ d c₁ c₂ ν₁ ν₂ ρ₁ ρ₂ : ℝ} (h1 : 0 < -(A₁ + A₂))
    (h3 : 0 < -(A₁ * d * c₂ * (1 + ρ₂ * ν₁) + A₂ * d * c₁ * (1 + ρ₁ * ν₂)))
    (h4 : 0 < d ^ 2 * c₁ * c₂ * (1 + ρ₁ * ν₂ + ρ₂ * ν₁))
    (hH : 0 < hurwitz3 (-(A₁ + A₂)) (A₁ * A₂ + d * c₁ * (1 + ρ₁ * ν₂) + d * c₂ * (1 + ρ₂ * ν₁))
      (-(A₁ * d * c₂ * (1 + ρ₂ * ν₁) + A₂ * d * c₁ * (1 + ρ₁ * ν₂)))
      (d ^ 2 * c₁ * c₂ * (1 + ρ₁ * ν₂ + ρ₂ * ν₁))) :
    (pat A₁ A₂ d c₁ c₂ ν₁ ν₂ ρ₁ ρ₂).IsHurwitz := by
  intro μ hμ
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not, det_pat] at hμ
  exact re_neg_of_quartic_eq_zero h1 h3 h4 hH hμ

private theorem hurwitz3_pat (A₁ A₂ d c₁ c₂ ν₁ ν₂ ρ₁ ρ₂ : ℝ) :
    hurwitz3 (-(A₁ + A₂)) (A₁ * A₂ + d * c₁ * (1 + ρ₁ * ν₂) + d * c₂ * (1 + ρ₂ * ν₁))
      (-(A₁ * d * c₂ * (1 + ρ₂ * ν₁) + A₂ * d * c₁ * (1 + ρ₁ * ν₂)))
      (d ^ 2 * c₁ * c₂ * (1 + ρ₁ * ν₂ + ρ₂ * ν₁)) =
    A₁ * A₂ * ((d * c₁ * (1 + ρ₁ * ν₂) - d * c₂ * (1 + ρ₂ * ν₁)) ^ 2 +
      -(A₁ + A₂) * -(A₁ * d * c₂ * (1 + ρ₂ * ν₁) + A₂ * d * c₁ * (1 + ρ₁ * ν₂))) +
    (A₁ + A₂) ^ 2 * (d ^ 2 * ρ₁ * ρ₂ * ν₁ * ν₂ * c₁ * c₂) := by
  unfold hurwitz3
  ring

-- The prey self-feedback at `E^i` is the page's weighted term.
private theorem selfFeedback_eq {r a K μ ν d : ℝ} (ha : 0 < a) (hK : 0 < K) (hμ : 0 < μ)
    (hν : ν = r * (K - μ) * (1 + μ) / (a * K)) (hφ : a * μ / (1 + μ) = d) :
    r * (1 - 2 * μ / K) - a / (1 + μ) ^ 2 * ν = r * μ * (K * a - a - K * d - d) / (a * K) := by
  rw [← hφ, hν]
  have : 0 < 1 + μ := by linarith
  field_simp
  ring

/-! ### Local stability for large prey self-damping -/

/-- **Local stability of the interior equilibrium of the two-patch predation-driven dispersal
model.** For the parameters of the model (prey growth rates $1$ and $r$, predation rates
$a_1, a_2$, carrying capacities $K_1, K_2$ and predator death rates $d_1 = d_2 = d$), let
$\mu_i = d / (a_i - d)$ and $\nu_i = r_i (K_i - \mu_i)(1 + \mu_i) / (a_i K_i)$, where $r_1 = 1$
and $r_2 = r$, with $0 < \mu_i < K_i$ and $(K_i - 1) / 2 < \mu_i$ for $i = 1, 2$. Then for all
dispersal constants $\rho_1, \rho_2 \ge 0$ the equilibrium $E^i = (\mu_1, \nu_1, \mu_2, \nu_2)$ is
locally exponentially stable.

Local asymptotic stability on the page is stated here as local exponential stability, relative
to the solutions defined on all of $[0, \infty)$; it implies Lyapunov stability and local
attraction.

Source: as stated on the repository page
[Stability of the two-patch Rosenzweig–MacArthur model with predation-driven dispersal](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/population-dynamics/evolutionary-games-graphs-and-within-host-models/stochastic-evolutionary-and-interacting-population-models/part-03/predator-dispersal-driven-by-predation-strength/stability-of-the-two-patch-rosenzweig-macarthur-model-with-predation-driven-dispersal.md),
which credits [Y. Kang, S. K. Sasmal and K. Messan, *A two-patch prey-predator model with
dispersal in predators driven by the strength of predation* (Theorem 3.6 (interior equilibrium
and its stability))][kang2015twopatch] (not read; unverified). -/
theorem interiorEquilibrium_stable (hd₁ : P.d₁ = d) (hd₂ : P.d₂ = d) (hμ₁ : μ₁ = d / (P.a₁ - d))
    (hμ₂ : μ₂ = d / (P.a₂ - d)) (hν₁ : ν₁ = (P.K₁ - μ₁) * (1 + μ₁) / (P.a₁ * P.K₁))
    (hν₂ : ν₂ = P.r * (P.K₂ - μ₂) * (1 + μ₂) / (P.a₂ * P.K₂)) (h₁ : 0 < μ₁ ∧ μ₁ < P.K₁)
    (h₂ : 0 < μ₂ ∧ μ₂ < P.K₂) (h₁' : (P.K₁ - 1) / 2 < μ₁) (h₂' : (P.K₂ - 1) / 2 < μ₂)
    {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 ≤ ρ₁) (hρ₂ : 0 ≤ ρ₂) :
    IsLocallyExponentiallyStable (P.field ρ₁ ρ₂) ![μ₁, ν₁, μ₂, ν₂] := by
  have hd : 0 < d := hd₁ ▸ P.d₁_pos
  have hφ₁ := (response_eq hd hμ₁ h₁.1).2
  have hφ₂ := (response_eq hd hμ₂ h₂.1).2
  obtain ⟨hE, hpos⟩ := interiorEquilibrium hd₁ hd₂ hμ₁ hμ₂ hν₁ hν₂ h₁ h₂ ρ₁ ρ₂
  have hν₁0 : 0 < ν₁ := hpos 1
  have hν₂0 : 0 < ν₂ := hpos 3
  have hK₁ := P.K₁_pos
  have hK₂ := P.K₂_pos
  have hr := P.r_pos
  set A₁ := 1 - 2 * μ₁ / P.K₁ - P.a₁ / (1 + μ₁) ^ 2 * ν₁ with hA₁
  set A₂ := P.r * (1 - 2 * μ₂ / P.K₂) - P.a₂ / (1 + μ₂) ^ 2 * ν₂ with hA₂
  set c₁ := P.a₁ / (1 + μ₁) ^ 2 * ν₁ with hc₁
  set c₂ := P.a₂ / (1 + μ₂) ^ 2 * ν₂ with hc₂
  have ha₁ := P.a₁_pos
  have ha₂ := P.a₂_pos
  have hc₁0 : 0 < c₁ := mul_pos (div_pos ha₁ (pow_pos (by linarith [h₁.1]) 2)) hν₁0
  have hc₂0 : 0 < c₂ := mul_pos (div_pos ha₂ (pow_pos (by linarith [h₂.1]) 2)) hν₂0
  -- the prey self-feedbacks are negative
  have hA₁0 : A₁ < 0 := by
    have e : A₁ = μ₁ * (P.K₁ - 1 - 2 * μ₁) / (P.K₁ * (1 + μ₁)) := by
      rw [hA₁, hc₁, hν₁]
      have : 0 < 1 + μ₁ := by linarith
      field_simp
      ring
    rw [e]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h₁.1 (by linarith)) (by nlinarith)
  have hA₂0 : A₂ < 0 := by
    have e : A₂ = P.r * μ₂ * (P.K₂ - 1 - 2 * μ₂) / (P.K₂ * (1 + μ₂)) := by
      rw [hA₂, hc₂, hν₂]
      have : 0 < 1 + μ₂ := by linarith
      field_simp
      ring
    rw [e]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos hr h₂.1) (by linarith))
      (by nlinarith)
  have hs₁ : 0 < 1 + ρ₁ * ν₂ := by positivity
  have hs₂ : 0 < 1 + ρ₂ * ν₁ := by positivity
  have h3 : 0 < -(A₁ * d * c₂ * (1 + ρ₂ * ν₁) + A₂ * d * c₁ * (1 + ρ₁ * ν₂)) := by
    have k1 : 0 < -A₁ * d * c₂ * (1 + ρ₂ * ν₁) :=
      mul_pos (mul_pos (mul_pos (neg_pos.2 hA₁0) hd) hc₂0) hs₂
    have k2 : 0 < -A₂ * d * c₁ * (1 + ρ₁ * ν₂) :=
      mul_pos (mul_pos (mul_pos (neg_pos.2 hA₂0) hd) hc₁0) hs₁
    linarith
  have hH : 0 < hurwitz3 (-(A₁ + A₂))
      (A₁ * A₂ + d * c₁ * (1 + ρ₁ * ν₂) + d * c₂ * (1 + ρ₂ * ν₁))
      (-(A₁ * d * c₂ * (1 + ρ₂ * ν₁) + A₂ * d * c₁ * (1 + ρ₁ * ν₂)))
      (d ^ 2 * c₁ * c₂ * (1 + ρ₁ * ν₂ + ρ₂ * ν₁)) := by
    rw [hurwitz3_pat]
    have k1 : 0 < A₁ * A₂ := mul_pos_of_neg_of_neg hA₁0 hA₂0
    have k2 : 0 < -(A₁ + A₂) * -(A₁ * d * c₂ * (1 + ρ₂ * ν₁) + A₂ * d * c₁ * (1 + ρ₁ * ν₂)) :=
      mul_pos (by linarith) h3
    have k3 : 0 ≤ (A₁ + A₂) ^ 2 * (d ^ 2 * ρ₁ * ρ₂ * ν₁ * ν₂ * c₁ * c₂) := by positivity
    have k4 := mul_pos k1 (add_pos_of_nonneg_of_pos
      (sq_nonneg (d * c₁ * (1 + ρ₁ * ν₂) - d * c₂ * (1 + ρ₂ * ν₁))) k2)
    linarith
  obtain ⟨δ, C, α, hδ, hC, hα, hdec⟩ := LinearizedStability.globalSolution_decay_of_hasFDerivAt hE
    (hasFDerivAt_interior hd₁ hd₂ hφ₁ hφ₂ h₁.1 h₂.1 ρ₁ ρ₂)
    (isHurwitz_pat (by linarith) h3 (by positivity) hH)
  exact ⟨δ, C, α, hδ, hC, hα, fun x hx hx0 t ht => hdec x hx hx0 t ht⟩

/-! ### Instability for a positive weighted sum -/

-- A real `4 × 4` matrix with positive trace has an eigenvalue with positive real part: the trace
-- is the sum of the complex eigenvalues.
private theorem exists_re_pos_of_trace_pos {A : Matrix (Fin 4) (Fin 4) ℝ} (h : 0 < A.trace) :
    ∃ μ ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)), 0 < μ.re := by
  set B := A.map (algebraMap ℝ ℂ) with hB
  have htr : B.trace = B.charpoly.roots.sum :=
    Matrix.trace_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits _)
  have hBtr : B.trace = (A.trace : ℂ) := by
    simp [hB, Matrix.trace]
  by_contra hall
  push Not at hall
  have hsum : ∀ s : Multiset ℂ, (∀ μ ∈ s, μ.re ≤ 0) → s.sum.re ≤ 0 := fun s => by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      intro hs
      rw [Multiset.sum_cons, Complex.add_re]
      exact add_nonpos (hs a (Multiset.mem_cons_self a s))
        (ih fun μ hμ => hs μ (Multiset.mem_cons_of_mem hμ))
  have hle := hsum _ fun μ hμ =>
    hall μ (Matrix.mem_spectrum_of_isRoot_charpoly (Polynomial.isRoot_of_mem_roots hμ))
  rw [← htr, hBtr, Complex.ofReal_re] at hle
  linarith

/-- **Instability of the interior equilibrium of the two-patch predation-driven dispersal
model.** For the parameters of the model (prey growth rates $1$ and $r$, predation rates
$a_1, a_2$, carrying capacities $K_1, K_2$ and predator death rates $d_1 = d_2 = d$), let
$\mu_i = d / (a_i - d)$ and $\nu_i = r_i (K_i - \mu_i)(1 + \mu_i) / (a_i K_i)$, where $r_1 = 1$
and $r_2 = r$, with $0 < \mu_i < K_i$ for $i = 1, 2$, and suppose that

$$\frac{\mu_1 (K_1 a_1 - a_1 - K_1 d - d)}{a_1 K_1} +
\frac{r \mu_2 (K_2 a_2 - a_2 - K_2 d - d)}{a_2 K_2} > 0.$$

Then for all dispersal constants $\rho_1, \rho_2$ the equilibrium
$E^i = (\mu_1, \nu_1, \mu_2, \nu_2)$ is unstable: there is $\varepsilon > 0$ such that for every
$\delta > 0$ some initial state within $\delta$ of $E^i$ starts a solution of the model on an
interval $[0, T]$ that reaches distance at least $\varepsilon$ from $E^i$, in the maximum norm.

The page states this for $\rho_1, \rho_2 \ge 0$; the statement here does not require it.
Instability is stated in this form, about solutions on bounded intervals, so that it does not
depend on solutions existing for all time.

Source: as stated on the repository page
[Stability of the two-patch Rosenzweig–MacArthur model with predation-driven dispersal](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/population-dynamics/evolutionary-games-graphs-and-within-host-models/stochastic-evolutionary-and-interacting-population-models/part-03/predator-dispersal-driven-by-predation-strength/stability-of-the-two-patch-rosenzweig-macarthur-model-with-predation-driven-dispersal.md),
which credits [Y. Kang, S. K. Sasmal and K. Messan, *A two-patch prey-predator model with
dispersal in predators driven by the strength of predation* (Theorem 3.6 (interior equilibrium
and its stability))][kang2015twopatch] (not read; unverified). -/
theorem interiorEquilibrium_unstable (hd₁ : P.d₁ = d) (hd₂ : P.d₂ = d)
    (hμ₁ : μ₁ = d / (P.a₁ - d)) (hμ₂ : μ₂ = d / (P.a₂ - d))
    (hν₁ : ν₁ = (P.K₁ - μ₁) * (1 + μ₁) / (P.a₁ * P.K₁))
    (hν₂ : ν₂ = P.r * (P.K₂ - μ₂) * (1 + μ₂) / (P.a₂ * P.K₂)) (h₁ : 0 < μ₁ ∧ μ₁ < P.K₁)
    (h₂ : 0 < μ₂ ∧ μ₂ < P.K₂)
    (hsum : 0 < μ₁ * (P.K₁ * P.a₁ - P.a₁ - P.K₁ * d - d) / (P.a₁ * P.K₁) +
      P.r * μ₂ * (P.K₂ * P.a₂ - P.a₂ - P.K₂ * d - d) / (P.a₂ * P.K₂)) (ρ₁ ρ₂ : ℝ) :
    ∃ ε > 0, ∀ δ > 0, ∃ x₀ : Fin 4 → ℝ, ‖x₀ - ![μ₁, ν₁, μ₂, ν₂]‖ < δ ∧ ∃ T : ℝ, 0 ≤ T ∧
      ∃ x : ℝ → Fin 4 → ℝ, x 0 = x₀ ∧ (∀ t ∈ Icc 0 T, HasDerivAt x (P.field ρ₁ ρ₂ (x t)) t) ∧
        ε ≤ ‖x T - ![μ₁, ν₁, μ₂, ν₂]‖ := by
  have hd : 0 < d := hd₁ ▸ P.d₁_pos
  have hφ₁ := (response_eq hd hμ₁ h₁.1).2
  have hφ₂ := (response_eq hd hμ₂ h₂.1).2
  have hE := (interiorEquilibrium hd₁ hd₂ hμ₁ hμ₂ hν₁ hν₂ h₁ h₂ ρ₁ ρ₂).1
  have hJ := hasFDerivAt_interior (ν₁ := ν₁) (ν₂ := ν₂) hd₁ hd₂ hφ₁ hφ₂ h₁.1 h₂.1 ρ₁ ρ₂
  -- the trace of the Jacobian matrix is the page's weighted sum
  have htr : 0 < (pat (1 - 2 * μ₁ / P.K₁ - P.a₁ / (1 + μ₁) ^ 2 * ν₁)
      (P.r * (1 - 2 * μ₂ / P.K₂) - P.a₂ / (1 + μ₂) ^ 2 * ν₂) d (P.a₁ / (1 + μ₁) ^ 2 * ν₁)
      (P.a₂ / (1 + μ₂) ^ 2 * ν₂) ν₁ ν₂ ρ₁ ρ₂).trace := by
    have e₁ := selfFeedback_eq (r := 1) (ν := ν₁) P.a₁_pos P.K₁_pos h₁.1 (by rw [hν₁]; ring) hφ₁
    have e₂ := selfFeedback_eq P.a₂_pos P.K₂_pos h₂.1 hν₂ hφ₂
    rw [one_mul, one_mul] at e₁
    have ht : (pat (1 - 2 * μ₁ / P.K₁ - P.a₁ / (1 + μ₁) ^ 2 * ν₁)
        (P.r * (1 - 2 * μ₂ / P.K₂) - P.a₂ / (1 + μ₂) ^ 2 * ν₂) d (P.a₁ / (1 + μ₁) ^ 2 * ν₁)
        (P.a₂ / (1 + μ₂) ^ 2 * ν₂) ν₁ ν₂ ρ₁ ρ₂).trace =
        (1 - 2 * μ₁ / P.K₁ - P.a₁ / (1 + μ₁) ^ 2 * ν₁) +
          (P.r * (1 - 2 * μ₂ / P.K₂) - P.a₂ / (1 + μ₂) ^ 2 * ν₂) := by
      simp [pat, Matrix.trace, Fin.sum_univ_four]
    rw [ht, e₁, e₂]
    exact hsum
  -- a `C¹` field equal to the model's field near `E^i`
  set E : Fin 4 → ℝ := ![μ₁, ν₁, μ₂, ν₂] with hE_def
  set r₀ := min μ₁ μ₂ with hr₀
  have hr₀0 : 0 < r₀ := lt_min h₁.1 h₂.1
  have hgood : ∀ u : Fin 4 → ℝ, ‖u - E‖ < r₀ → 0 < u 0 ∧ 0 < u 2 := fun u hu => by
    have h0 := (norm_le_pi_norm (u - E) 0).trans_lt hu
    have h2 := (norm_le_pi_norm (u - E) 2).trans_lt hu
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_lt] at h0 h2
    have e0 : E 0 = μ₁ := rfl
    have e2 : E 2 = μ₂ := rfl
    rw [e0] at h0
    rw [e2] at h2
    constructor <;> linarith [min_le_left μ₁ μ₂, min_le_right μ₁ μ₂]
  let χ : ContDiffBump E := ⟨r₀ / 4, r₀ / 2, by positivity, by linarith⟩
  let φ : (Fin 4 → ℝ) → Fin 4 → ℝ := fun u => E + χ u • (u - E)
  have hφ : ContDiff ℝ 1 φ :=
    contDiff_const.add (χ.contDiff.smul (contDiff_id.sub contDiff_const))
  have hφr : ∀ u, ‖φ u - E‖ < r₀ := fun u => by
    have e : φ u - E = χ u • (u - E) := by simp only [φ, add_sub_cancel_left]
    rw [e, norm_smul, Real.norm_eq_abs, abs_of_nonneg χ.nonneg]
    by_cases hu : ‖u - E‖ < r₀ / 2
    · calc χ u * ‖u - E‖ ≤ 1 * ‖u - E‖ := mul_le_mul_of_nonneg_right χ.le_one (norm_nonneg _)
        _ < r₀ := by linarith
    · push Not at hu
      rw [χ.zero_of_le_dist (by rw [dist_eq_norm]; exact hu), zero_mul]
      exact hr₀0
  have hφid : ∀ u, ‖u - E‖ ≤ r₀ / 4 → φ u = u := fun u hu => by
    have h1 : χ u = 1 := χ.one_of_mem_closedBall (by rw [mem_closedBall, dist_eq_norm]; exact hu)
    simp only [φ, h1, one_smul, add_sub_cancel]
  set f : (Fin 4 → ℝ) → Fin 4 → ℝ := fun u => P.field ρ₁ ρ₂ (φ u) with hf
  have hfC1 : ContDiff ℝ 1 f := by
    rw [contDiff_iff_contDiffAt]
    intro u
    obtain ⟨g0, g2⟩ := hgood (φ u) (hφr u)
    exact (contDiffAt_field ρ₁ ρ₂ (add_pos one_pos g0).ne' (add_pos one_pos g2).ne').comp u
      hφ.contDiffAt
  have hφE : φ E = E := hφid E (by simp only [sub_self, norm_zero]; positivity)
  have hf0 : f E = 0 := by simp only [f, hφE, hE]
  have hfA := hJ.congr_of_eventuallyEq (f₁ := f) (by
    filter_upwards [ball_mem_nhds E (by positivity : (0 : ℝ) < r₀ / 4)] with u hu
    rw [mem_ball, dist_eq_norm] at hu
    simp only [f, hφid u hu.le])
  obtain ⟨ε₀, hε₀, hinst⟩ := LinearizedInstability.exists_unstable_of_hasFDerivAt hf0 hfC1 hfA
    (exists_re_pos_of_trace_pos htr)
  -- the escape radius, and the first time a solution segment reaches it
  refine ⟨min ε₀ (r₀ / 4), lt_min hε₀ (by positivity), fun δ hδ => ?_⟩
  set ε := min ε₀ (r₀ / 4) with hε_def
  have hε : 0 < ε := lt_min hε₀ (by positivity)
  obtain ⟨x₀, hx₀, T, hT, x, hx0, hxd, hxT⟩ := hinst (min δ ε) (lt_min hδ hε)
  have hx₀δ : ‖x₀ - E‖ < δ := hx₀.trans_le (min_le_left _ _)
  have hxc : ContinuousOn (fun t => ‖x t - E‖) (Icc 0 T) := fun t ht =>
    ((hxd t ht).continuousAt.sub continuousAt_const).norm.continuousWithinAt
  set S := {t ∈ Icc 0 T | ε ≤ ‖x t - E‖} with hS
  have hSc : IsClosed S := hxc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hSne : S.Nonempty := ⟨T, ⟨hT, le_rfl⟩, (min_le_left _ _).trans hxT⟩
  have hSbdd : BddBelow S := ⟨0, fun t ht => ht.1.1⟩
  have hτS : sInf S ∈ S := hSc.csInf_mem hSne hSbdd
  obtain ⟨⟨hτ0, hτT⟩, hτε⟩ := hτS
  have hbefore : ∀ t ∈ Ico 0 (sInf S), ‖x t - E‖ < ε := fun t ht => by
    by_contra h
    push Not at h
    exact absurd (csInf_le hSbdd ⟨⟨ht.1, ht.2.le.trans hτT⟩, h⟩) (not_le.2 ht.2)
  have hτpos : 0 < sInf S := by
    rcases eq_or_lt_of_le hτ0 with h | h
    · rw [← h, hx0] at hτε
      have := hx₀.trans_le (min_le_right δ ε)
      linarith
    · exact h
  have hin : ∀ t ∈ Icc 0 (sInf S), ‖x t - E‖ ≤ ε := fun t ht => by
    rcases eq_or_lt_of_le ht.2 with h | h
    · rw [h]
      have hc' : ContinuousWithinAt (fun t => ‖x t - E‖) (Iio (sInf S)) (sInf S) :=
        ((hxd _ ⟨hτ0, hτT⟩).continuousAt.sub continuousAt_const).norm.continuousWithinAt
      refine le_of_tendsto hc' ?_
      filter_upwards [Ioo_mem_nhdsLT hτpos] with s hs using (hbefore s ⟨hs.1.le, hs.2⟩).le
    · exact (hbefore t ⟨ht.1, h⟩).le
  refine ⟨x₀, hx₀δ, sInf S, hτ0, x, hx0, fun t ht => ?_, hτε⟩
  have hball : ‖x t - E‖ ≤ r₀ / 4 := (hin t ht).trans (min_le_right _ _)
  have hd' := hxd t ⟨ht.1, ht.2.trans hτT⟩
  simp only [f, hφid _ hball] at hd'
  exact hd'

/-! ### Stabilization by balanced dispersal -/

/-- **Stabilization of the interior equilibrium by balanced dispersal in the two-patch
predation-driven dispersal model.** For the parameters of the model (prey growth rates $1$ and
$r$, predation rates $a_1, a_2$, carrying capacities $K_1, K_2$ and predator death rates
$d_1 = d_2 = d$), let $\mu_i = d / (a_i - d)$ and
$\nu_i = r_i (K_i - \mu_i)(1 + \mu_i) / (a_i K_i)$, where $r_1 = 1$ and $r_2 = r$, with
$0 < \mu_i < K_i$ for $i = 1, 2$, and suppose that

$$\frac{\mu_1 (K_1 a_1 - a_1 - K_1 d - d)}{a_1 K_1} +
\frac{r \mu_2 (K_2 a_2 - a_2 - K_2 d - d)}{a_2 K_2} < 0.$$

Then for every sufficiently large $R$ the equilibrium $E^i = (\mu_1, \nu_1, \mu_2, \nu_2)$ is
locally exponentially stable for the dispersal constants $\rho_1 = R \mu_1 (1 + \mu_1)$ and
$\rho_2 = R \mu_2 (1 + \mu_2)$.

The repository page states that, if
$(K_1 a_1 - a_1 - K_1 d - d)(K_2 a_2 - a_2 - K_2 d - d) < 0$, the sum above is negative and
$K_i a_i - a_i - K_i d - d > 0$ for some $i$, then $E^i$ is locally asymptotically stable for
all sufficiently large dispersal constants $\rho_1, \rho_2$; stated here is local exponential
stability for the dispersal constants $\rho_i = R \mu_i (1 + \mu_i)$ with $R$ sufficiently
large, under the negative sum alone.

Source: as stated on the repository page
[Stability of the two-patch Rosenzweig–MacArthur model with predation-driven dispersal](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/population-dynamics/evolutionary-games-graphs-and-within-host-models/stochastic-evolutionary-and-interacting-population-models/part-03/predator-dispersal-driven-by-predation-strength/stability-of-the-two-patch-rosenzweig-macarthur-model-with-predation-driven-dispersal.md),
which credits [Y. Kang, S. K. Sasmal and K. Messan, *A two-patch prey-predator model with
dispersal in predators driven by the strength of predation* (Theorem 3.6 (interior equilibrium
and its stability))][kang2015twopatch] (not read; unverified). -/
theorem interiorEquilibrium_stable_balanced (hd₁ : P.d₁ = d) (hd₂ : P.d₂ = d)
    (hμ₁ : μ₁ = d / (P.a₁ - d)) (hμ₂ : μ₂ = d / (P.a₂ - d))
    (hν₁ : ν₁ = (P.K₁ - μ₁) * (1 + μ₁) / (P.a₁ * P.K₁))
    (hν₂ : ν₂ = P.r * (P.K₂ - μ₂) * (1 + μ₂) / (P.a₂ * P.K₂)) (h₁ : 0 < μ₁ ∧ μ₁ < P.K₁)
    (h₂ : 0 < μ₂ ∧ μ₂ < P.K₂)
    (hsum : μ₁ * (P.K₁ * P.a₁ - P.a₁ - P.K₁ * d - d) / (P.a₁ * P.K₁) +
      P.r * μ₂ * (P.K₂ * P.a₂ - P.a₂ - P.K₂ * d - d) / (P.a₂ * P.K₂) < 0) :
    ∀ᶠ R in atTop, IsLocallyExponentiallyStable
      (P.field (R * (μ₁ * (1 + μ₁))) (R * (μ₂ * (1 + μ₂)))) ![μ₁, ν₁, μ₂, ν₂] := by
  have hd : 0 < d := hd₁ ▸ P.d₁_pos
  have hφ₁ := (response_eq hd hμ₁ h₁.1).2
  have hφ₂ := (response_eq hd hμ₂ h₂.1).2
  have hpos := (interiorEquilibrium hd₁ hd₂ hμ₁ hμ₂ hν₁ hν₂ h₁ h₂ 0 0).2
  have hν₁0 : 0 < ν₁ := hpos 1
  have hν₂0 : 0 < ν₂ := hpos 3
  have ha₁ := P.a₁_pos
  have ha₂ := P.a₂_pos
  have hμ₁1 : 0 < 1 + μ₁ := by linarith [h₁.1]
  have hμ₂1 : 0 < 1 + μ₂ := by linarith [h₂.1]
  have e₁ := selfFeedback_eq (r := 1) (ν := ν₁) ha₁ P.K₁_pos h₁.1 (by rw [hν₁]; ring) hφ₁
  have e₂ := selfFeedback_eq ha₂ P.K₂_pos h₂.1 hν₂ hφ₂
  rw [one_mul, one_mul] at e₁
  set A₁ := 1 - 2 * μ₁ / P.K₁ - P.a₁ / (1 + μ₁) ^ 2 * ν₁ with hA₁
  set A₂ := P.r * (1 - 2 * μ₂ / P.K₂) - P.a₂ / (1 + μ₂) ^ 2 * ν₂ with hA₂
  set c₁ := P.a₁ / (1 + μ₁) ^ 2 * ν₁ with hc₁
  set c₂ := P.a₂ / (1 + μ₂) ^ 2 * ν₂ with hc₂
  have hc₁0 : 0 < c₁ := mul_pos (div_pos ha₁ (pow_pos hμ₁1 2)) hν₁0
  have hc₂0 : 0 < c₂ := mul_pos (div_pos ha₂ (pow_pos hμ₂1 2)) hν₂0
  have hs : 0 < -(A₁ + A₂) := by linarith
  -- `cᵢ μᵢ (1 + μᵢ) = d νᵢ`
  have hc₁κ : c₁ * (μ₁ * (1 + μ₁)) = d * ν₁ := by
    rw [hc₁, ← hφ₁]
    field_simp
  have hc₂κ : c₂ * (μ₂ * (1 + μ₂)) = d * ν₂ := by
    rw [hc₂, ← hφ₂]
    field_simp
  set s := -(A₁ + A₂) with hs_def
  set w := d ^ 2 * ν₁ * ν₂ with hw_def
  have hw : 0 < w := by positivity
  set m₃ := -(A₁ * (d * c₂) + A₂ * (d * c₁)) with hm₃
  -- for large `R` the Routh–Hurwitz conditions hold
  have hb3 : ∀ᶠ R in atTop, 0 < m₃ + s * w * R :=
    (tendsto_atTop_add_const_left _ _
      (tendsto_id.const_mul_atTop (mul_pos hs hw))).eventually_gt_atTop 0
  have hΔ : ∀ᶠ R in atTop,
      0 < A₁ * A₂ * ((d * (c₁ - c₂)) ^ 2 + s * (m₃ + s * w * R)) + s ^ 2 * (w ^ 2 * R ^ 2) := by
    have ht : Tendsto (fun R : ℝ => A₁ * A₂ * ((d * (c₁ - c₂)) ^ 2 + s * m₃) +
        R * (A₁ * A₂ * s ^ 2 * w + s ^ 2 * w ^ 2 * R)) atTop atTop :=
      tendsto_atTop_add_const_left _ _ (tendsto_id.atTop_mul_atTop₀
        (tendsto_atTop_add_const_left _ _
          (tendsto_id.const_mul_atTop (mul_pos (pow_pos hs 2) (pow_pos hw 2)))))
    filter_upwards [ht.eventually_gt_atTop 0] with R hR
    have e : A₁ * A₂ * ((d * (c₁ - c₂)) ^ 2 + s * (m₃ + s * w * R)) + s ^ 2 * (w ^ 2 * R ^ 2) =
        A₁ * A₂ * ((d * (c₁ - c₂)) ^ 2 + s * m₃) +
          R * (A₁ * A₂ * s ^ 2 * w + s ^ 2 * w ^ 2 * R) := by ring
    rw [e]
    exact hR
  filter_upwards [hb3, hΔ, eventually_ge_atTop 0] with R hb3R hΔR hR
  have hb3e : -(A₁ * d * c₂ * (1 + R * (μ₂ * (1 + μ₂)) * ν₁) +
      A₂ * d * c₁ * (1 + R * (μ₁ * (1 + μ₁)) * ν₂)) = m₃ + s * w * R := by
    rw [hm₃, hs_def, hw_def]
    linear_combination (-(A₁ * d * R * ν₁)) * hc₂κ + (-(A₂ * d * R * ν₂)) * hc₁κ
  have hPe : d * c₁ * (1 + R * (μ₁ * (1 + μ₁)) * ν₂) - d * c₂ * (1 + R * (μ₂ * (1 + μ₂)) * ν₁) =
      d * (c₁ - c₂) := by
    linear_combination (d * R * ν₂) * hc₁κ - (d * R * ν₁) * hc₂κ
  have hQe : d ^ 2 * (R * (μ₁ * (1 + μ₁))) * (R * (μ₂ * (1 + μ₂))) * ν₁ * ν₂ * c₁ * c₂ =
      w ^ 2 * R ^ 2 := by
    rw [hw_def]
    linear_combination (d ^ 2 * R ^ 2 * ν₁ * ν₂ * (c₂ * (μ₂ * (1 + μ₂)))) * hc₁κ +
      (d ^ 2 * R ^ 2 * ν₁ * ν₂ * (d * ν₁)) * hc₂κ
  have h3 := hb3e ▸ hb3R
  have hH : 0 < hurwitz3 (-(A₁ + A₂))
      (A₁ * A₂ + d * c₁ * (1 + R * (μ₁ * (1 + μ₁)) * ν₂) +
        d * c₂ * (1 + R * (μ₂ * (1 + μ₂)) * ν₁))
      (-(A₁ * d * c₂ * (1 + R * (μ₂ * (1 + μ₂)) * ν₁) +
        A₂ * d * c₁ * (1 + R * (μ₁ * (1 + μ₁)) * ν₂)))
      (d ^ 2 * c₁ * c₂ * (1 + R * (μ₁ * (1 + μ₁)) * ν₂ + R * (μ₂ * (1 + μ₂)) * ν₁)) := by
    rw [hurwitz3_pat, hPe, hb3e, hQe]
    have e : (A₁ + A₂) ^ 2 = s ^ 2 := by rw [hs_def]; ring
    rw [e]
    exact hΔR
  have hρ₁ : 0 ≤ R * (μ₁ * (1 + μ₁)) := mul_nonneg hR (mul_nonneg h₁.1.le hμ₁1.le)
  have hρ₂ : 0 ≤ R * (μ₂ * (1 + μ₂)) := mul_nonneg hR (mul_nonneg h₂.1.le hμ₂1.le)
  have hE := (interiorEquilibrium hd₁ hd₂ hμ₁ hμ₂ hν₁ hν₂ h₁ h₂ (R * (μ₁ * (1 + μ₁)))
    (R * (μ₂ * (1 + μ₂)))).1
  obtain ⟨δ, C, α, hδ, hC, hα, hdec⟩ := LinearizedStability.globalSolution_decay_of_hasFDerivAt hE
    (hasFDerivAt_interior hd₁ hd₂ hφ₁ hφ₂ h₁.1 h₂.1 _ _)
    (isHurwitz_pat hs h3 (by positivity) hH)
  exact ⟨δ, C, α, hδ, hC, hα, fun x hx hx0 t ht => hdec x hx hx0 t ht⟩

end Params

end Domains.Biology.Ecology.TwoPatchPredationDispersal

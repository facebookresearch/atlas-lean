/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import MathlibExt.Algebra.Polynomial.RouthHurwitzCubic
import MathlibExt.Analysis.ODE.ComparisonBounds
import MathlibExt.Analysis.ODE.LyapunovStability
import MathlibExt.Analysis.ODE.MaximalSolution
import MathlibExt.Analysis.SpecialFunctions.LogSumExp
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Threshold dynamics of the SIRV model with logit vaccination decisions

Susceptible, infected, recovered and vaccinated numbers `x = (S, I, R, V)` (`x 0, x 1, x 2, x 3`)
satisfy (Xu–Cressman 2014, system (1))

  `Ṡ = A - β S I / N^q - d S - S φ`,   `İ = β S I / N^q - (r + d) I`,
  `Ṙ = r I - d R`,   `V̇ = S φ - d V`,

with total `N = S + I + R + V` and per-capita vaccination rate `φ = ϕ s(W)`. Here
`s(W) = e^{k W_p} / (e^{k W_p} + e^{k W_n}) = 1 / (1 + e^{-k W})` is the smoothed best response
(logit rule) of rationality `k` to the payoff difference `W = W_p - W_n` between the force of
infection `W_p = β I / N^q` and a perceived vaccination cost `W_n = α`.

With `A, d > 0`, `q ∈ [0, 1]` and `k, ϕ, β, r ≥ 0`, `sirv_logit_threshold_dynamics` proves the
logit identities and limits of `s`; `N' = A - d N`, the positive invariance of `ℝ⁴₊` and of
`Γ = {x ∈ ℝ⁴₊ : N ≤ A / d}`, and the global attraction of `Γ`; that the disease-free equilibrium
`E₀` is the only equilibrium with `I = 0`, and `R₀ = ρ(F V⁻¹)`; Theorem 1 (if `R₀ < 1`, `E₀` is
the only equilibrium in `Γ` and is locally exponentially stable; if `R₀ > 1`, it is unstable) and
Theorem 2 (if `R₀ > 1`, there is a unique equilibrium in `Γ` with `I > 0`, and it is locally
exponentially stable); and how `R₀` depends on `k` (monotone for `α ≥ 0`, strictly increasing for
`α, ϕ, β > 0`, and tending to its value without vaccination as `k → ∞` for `α > 0`) and its value
at `α = 0`.

## Main definitions

* `Params`, `vaccProb`, `field`: the parameters, the smoothed best response and the vector field.
* `IsSolutionOn`, `IsSolution`: solutions on `[0, T]` and forward solutions.
* `dfe`, `R0`: the disease-free equilibrium `E₀` and the basic reproduction number.

Auxiliary notation: `total` (`N`), `payoffAt` (`W`), `incidenceAt` (`β S I / N^q`), `fieldAt`
(the field computed with a given total), `region` (`Γ`), and the `1 × 1` next-generation matrices
`ngmF` and `ngmV`.

## Main results

* `sirv_logit_threshold_dynamics`: the threshold theorems (Xu–Cressman 2014, Theorems 1 and 2)
  together with the logit rule, the region `Γ`, the disease-free equilibrium `E₀`, `R₀` by the
  next-generation method, and the dependence of `R₀` on `k` and `α`.

## Implementation notes

* `N ^ q` is Mathlib's real power `Real.rpow` and division by zero gives `0`. In `ℝ⁴₊` only the
  origin has `N = 0`, and there both terms that divide by `N ^ q` vanish, since `S = I = 0`.
* The hypotheses `β ≥ 0` and `r ≥ 0` are used: for `r < 0` the recovered number leaves `ℝ⁴₊`
  from `R = 0` whenever `I > 0` (so `Γ` is not positively invariant), and an equilibrium with
  `I > 0` has `R = r I / d < 0` (so it is not in `Γ`); for `β < 0` (with `A, d > 0` and
  `ϕ, r ≥ 0`), `F < 0` and `ρ(F V⁻¹) = |R₀| ≠ R₀`.
* Positive invariance uses barrier arguments (`ComparisonBounds.le_of_lt_on_eq`); near a solution
  that starts at the origin it uses `S'(0) = A = N'(0)` to bound `β S / N^q`.
* Local stability is Lyapunov's indirect method
  (`LinearizedStability.globalSolution_decay_of_hasFDerivAt`), with forward solutions near the
  equilibrium obtained from a Lipschitz extension of the field off a ball
  (`LipschitzOnWith.extend_pi`, `MaximalSolutionWanted.ode_global_exists_of_global_lipschitz`).
  Every column of the Jacobian adds up to `-d`, so an eigenvector with eigenvalue `μ ≠ -d` has
  coordinates adding up to `0`, which reduces the eigenvalue problem to the `(S, I)` block with
  `N` frozen; at `E₀` when `R₀ < 1`, and at the endemic equilibrium, that block has negative trace
  and positive determinant (`Polynomial.isHurwitz_monicQuadratic_iff`). For `E₀` the sign of
  `F - V` comes from `R₀ < 1` by the threshold theorem
  `NextGenerationMatrix.isHurwitz_sub_iff_R0_lt_one`.
* Instability of `E₀` for `R₀ > 1` is an escape argument: near `E₀` on the invariant face
  `N = A / d` of `Γ`, `I' ≥ κ I` with `κ = (F - V) / 2 > 0`, so `I` grows exponentially. Forward
  solutions on that face exist by `MaximalSolutionWanted.ode_maximal_solution_exit_compact`.
* The endemic equilibrium has `S = (r + d) / c` with `c = β / (A / d)^q`, and its `I` is the zero
  of a strictly decreasing function, found by the intermediate value theorem.

## References

* F. Xu and R. Cressman, "Disease control through voluntary vaccination decisions based on the
  smoothed best response", Computational and Mathematical Methods in Medicine 2014 (2014) 825734,
  Eqs. (1)–(8), Theorems 1 and 2, and the Appendix.
* P. van den Driessche and J. Watmough, *Reproduction numbers and sub-threshold endemic equilibria
  for compartmental models of disease transmission*, Math. Biosci. 180 (2002) 29–48.
-/

@[expose] public section

open Real Filter Set Matrix
open scoped Topology

namespace Domains.Biology.Epidemiology.SIRVLogitVaccination

/-- **Parameters of the SIRV model with logit vaccination decisions.** The recruitment rate `A`,
the transmission coefficient `β`, the death rate `d`, the recovery rate `r`, the incidence exponent
`q`, the perceived cost `α` of vaccination, the degree of rationality `k`, and the fraction `ϕ` of
susceptibles facing the vaccination decision per unit time. The fields are arbitrary real numbers;
each theorem states the conditions it uses.

Source: F. Xu and R. Cressman, "Disease control through voluntary vaccination decisions based on the
smoothed best response", Computational and Mathematical Methods in Medicine 2014 (2014) 825734,
Section 2 (system (1)) and Section 2.1 (Eqs. (4)–(5) and the vaccination rate `φ = ϕ s`). -/
structure Params where
  /-- recruitment rate `A` -/
  A : ℝ
  /-- transmission coefficient `β` -/
  β : ℝ
  /-- death rate `d` -/
  d : ℝ
  /-- recovery rate `r` -/
  r : ℝ
  /-- incidence exponent `q` -/
  q : ℝ
  /-- perceived cost `α` of vaccination -/
  α : ℝ
  /-- degree of rationality `k` -/
  k : ℝ
  /-- fraction `ϕ` of susceptibles facing the decision per unit time -/
  ϕ : ℝ

/-- **Smoothed best response of the SIRV model with logit vaccination decisions.** For the
degree of rationality `k` and the payoff difference `W`,
`vaccProb k W = sigmoid (k W) = 1 / (1 + e^{-k W})` (Mathlib's `Real.sigmoid`).

Source: F. Xu and R. Cressman, "Disease control through voluntary vaccination decisions based on the
smoothed best response", Computational and Mathematical Methods in Medicine 2014 (2014) 825734,
Eqs. (4)–(5) (the smoothed best response `s`). -/
noncomputable def vaccProb (k W : ℝ) : ℝ := sigmoid (k * W)

-- The total population `N = S + I + R + V` of a state `(S, I, R, V) = (x 0, x 1, x 2, x 3)`.
def total (x : Fin 4 → ℝ) : ℝ := x 0 + x 1 + x 2 + x 3

-- The incidence `β S I / n^q` computed with a given total `n`.
noncomputable def incidenceAt (p : Params) (n : ℝ) (x : Fin 4 → ℝ) : ℝ :=
  p.β * x 0 * x 1 / n ^ p.q

-- The payoff difference `W = β I / n^q - α` computed with a given total `n`.
noncomputable def payoffAt (p : Params) (n : ℝ) (x : Fin 4 → ℝ) : ℝ :=
  p.β * x 1 / n ^ p.q - p.α

-- The SIRV vector field computed with a given total `n` in the incidence and the payoff.
noncomputable def fieldAt (p : Params) (n : ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![p.A - incidenceAt p n x - p.d * x 0 - x 0 * (p.ϕ * vaccProb p.k (payoffAt p n x)),
    incidenceAt p n x - (p.r + p.d) * x 1,
    p.r * x 1 - p.d * x 2,
    x 0 * (p.ϕ * vaccProb p.k (payoffAt p n x)) - p.d * x 3]

/-- **Vector field of the SIRV model with logit vaccination decisions.** For a state
`x = (S, I, R, V)` (`x 0, x 1, x 2, x 3`) with total `N = S + I + R + V`, `field p x` is
`(A - β S I / N^q - d S - S φ, β S I / N^q - (r + d) I, r I - d R, S φ - d V)`, where
`φ = ϕ s(β I / N^q - α)` and `s = vaccProb k`. Here `N ^ q` is Mathlib's real power `Real.rpow`
(so `0 ^ q = 0` for `q ≠ 0` and `0 ^ 0 = 1`) and division by zero gives `0`.

Source: F. Xu and R. Cressman, "Disease control through voluntary vaccination decisions based on the
smoothed best response", Computational and Mathematical Methods in Medicine 2014 (2014) 825734,
system (1), with `φ = ϕ s(W)` and `W = β I / N^q - α` from Section 2.1. Standard; not stated in the
cited source: the conventions for `N ^ q` and for division by zero. -/
noncomputable def field (p : Params) (x : Fin 4 → ℝ) : Fin 4 → ℝ := fieldAt p (total x) x

-- The region `Γ = {x ∈ ℝ⁴₊ : N ≤ A / d}`.
def region (p : Params) : Set (Fin 4 → ℝ) := {x | (∀ i, 0 ≤ x i) ∧ total x ≤ p.A / p.d}

/-- **Solutions of the SIRV model with logit vaccination decisions up to a time `T`.** The path
`x : ℝ → (Fin 4 → ℝ)` has, at every `t ∈ [0, T]`, a two-sided derivative equal to
`field p (x t)`.

Source: standard; not stated in the cited source. -/
def IsSolutionOn (p : Params) (T : ℝ) (x : ℝ → Fin 4 → ℝ) : Prop :=
  ∀ t ∈ Icc 0 T, HasDerivAt x (field p (x t)) t

/-- **Forward solutions of the SIRV model with logit vaccination decisions.** The path
`x : ℝ → (Fin 4 → ℝ)` has, at every `t ≥ 0`, a two-sided derivative equal to `field p (x t)`.

Source: standard; not stated in the cited source. -/
def IsSolution (p : Params) (x : ℝ → Fin 4 → ℝ) : Prop :=
  ∀ t, 0 ≤ t → HasDerivAt x (field p (x t)) t

/-- **Disease-free state of the SIRV model with logit vaccination decisions.**
`dfe p = (S₀*, 0, 0, V₀*)` with `S₀* = A / (d + ϕ s(-α))` and `V₀* = ϕ s(-α) S₀* / d`, where
`s = vaccProb k`; division by zero gives `0`.

Source: F. Xu and R. Cressman, "Disease control through voluntary vaccination decisions based on the
smoothed best response", Computational and Mathematical Methods in Medicine 2014 (2014) 825734,
Eq. (7). -/
noncomputable def dfe (p : Params) : Fin 4 → ℝ :=
  ![p.A / (p.d + p.ϕ * vaccProb p.k (-p.α)), 0, 0,
    p.ϕ * vaccProb p.k (-p.α) * (p.A / (p.d + p.ϕ * vaccProb p.k (-p.α))) / p.d]

/-- **Basic reproduction number of the SIRV model with logit vaccination decisions.**
`R0 p = 2 β A / ((A / d)^q (r + d) (2 d + ϕ (1 - tanh (k α / 2))))`, where `(A / d)^q` is
Mathlib's real power and division by zero gives `0`.

Source: F. Xu and R. Cressman, "Disease control through voluntary vaccination decisions based on the
smoothed best response", Computational and Mathematical Methods in Medicine 2014 (2014) 825734,
Eq. (8). -/
noncomputable def R0 (p : Params) : ℝ :=
  2 * p.β * p.A /
    ((p.A / p.d) ^ p.q * (p.r + p.d) * (2 * p.d + p.ϕ * (1 - tanh (p.k * p.α / 2))))

-- The `1 × 1` new-infection matrix `F = (β S₀* / (A / d)^q)` of the next-generation method.
noncomputable def ngmF (p : Params) : Matrix (Fin 1) (Fin 1) ℝ :=
  (p.β * dfe p 0 / (p.A / p.d) ^ p.q) • 1

-- The `1 × 1` transition matrix `V = (r + d)` of the next-generation method.
noncomputable def ngmV (p : Params) : Matrix (Fin 1) (Fin 1) ℝ := (p.r + p.d) • 1

/-! ### The smoothed best response -/

private theorem sigmoid_eq_tanh (x : ℝ) : sigmoid x = (1 + tanh (x / 2)) / 2 := by
  have h1 : exp (-x) = exp (-(x / 2)) * exp (-(x / 2)) := by rw [← exp_add]; ring_nf
  have h2 : exp (-(x / 2)) = (exp (x / 2))⁻¹ := exp_neg _
  have ha : 0 < exp (x / 2) := exp_pos _
  rw [sigmoid_def, tanh_eq, h1, h2]
  field_simp
  ring

theorem vaccProb_pos (k W : ℝ) : 0 < vaccProb k W := sigmoid_pos _

theorem vaccProb_lt_one (k W : ℝ) : vaccProb k W < 1 := sigmoid_lt_one _

theorem vaccProb_eq_tanh (k W : ℝ) : vaccProb k W = (1 + tanh (k * W / 2)) / 2 :=
  sigmoid_eq_tanh _

theorem vaccProb_sub (k Wp Wn : ℝ) :
    vaccProb k (Wp - Wn) = exp (k * Wp) / (exp (k * Wp) + exp (k * Wn)) := by
  have h := softmax_pair (k * Wn) (k * Wp)
  rw [softmax, Fin.sum_univ_two] at h
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h
  rw [vaccProb, mul_sub, ← h, add_comm]

theorem vaccProb_zero (W : ℝ) : vaccProb 0 W = 1 / 2 := by
  simp [vaccProb]

theorem vaccProb_mono {k : ℝ} (hk : 0 ≤ k) {W W' : ℝ} (h : W ≤ W') :
    vaccProb k W ≤ vaccProb k W' :=
  sigmoid_le (mul_le_mul_of_nonneg_left h hk)

theorem tendsto_vaccProb_of_pos {W : ℝ} (hW : 0 < W) :
    Tendsto (fun k => vaccProb k W) atTop (𝓝 1) :=
  tendsto_sigmoid_atTop.comp (tendsto_id.atTop_mul_const hW)

theorem tendsto_vaccProb_of_neg {W : ℝ} (hW : W < 0) :
    Tendsto (fun k => vaccProb k W) atTop (𝓝 0) :=
  tendsto_sigmoid_atBot.comp (tendsto_id.atTop_mul_const_of_neg hW)

-- `s(-α) = (1 - tanh (k α / 2)) / 2`: the smoothed best response at the payoff difference `-α`
-- of a state with `I = 0`.
theorem vaccProb_neg_eq (k α : ℝ) : vaccProb k (-α) = (1 - tanh (k * α / 2)) / 2 := by
  rw [vaccProb_eq_tanh, mul_neg, neg_div, tanh_neg, sub_eq_add_neg]

/-! ### Algebra of the vector field -/

variable {p : Params}

-- The four rates add up to `A - d N`, whatever total `n` the incidence and payoff use.
theorem sum_fieldAt (p : Params) (n : ℝ) (x : Fin 4 → ℝ) :
    fieldAt p n x 0 + fieldAt p n x 1 + fieldAt p n x 2 + fieldAt p n x 3 =
      p.A - p.d * total x := by
  simp only [fieldAt, total, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  ring

theorem field_zero_eq (p : Params) (x : Fin 4 → ℝ) :
    field p x 0 = p.A - incidenceAt p (total x) x - p.d * x 0 -
      x 0 * (p.ϕ * vaccProb p.k (payoffAt p (total x) x)) := rfl

theorem field_one_eq (p : Params) (x : Fin 4 → ℝ) :
    field p x 1 = (p.β * x 0 / total x ^ p.q - (p.r + p.d)) * x 1 := by
  have h : field p x 1 = p.β * x 0 * x 1 / total x ^ p.q - (p.r + p.d) * x 1 := rfl
  rw [h, sub_mul, div_mul_eq_mul_div]

theorem field_two_eq (p : Params) (x : Fin 4 → ℝ) : field p x 2 = p.r * x 1 - p.d * x 2 := rfl

theorem field_three_eq (p : Params) (x : Fin 4 → ℝ) :
    field p x 3 = x 0 * (p.ϕ * vaccProb p.k (payoffAt p (total x) x)) - p.d * x 3 := rfl

-- With no susceptibles, `S` grows at rate `A`.
theorem field_zero_of_eq_zero (p : Params) {x : Fin 4 → ℝ} (h : x 0 = 0) : field p x 0 = p.A := by
  rw [field_zero_eq, incidenceAt, h]
  simp

/-! ### The disease-free equilibrium and `R₀` -/

-- `d + ϕ s(-α) > 0` for `d > 0` and `ϕ ≥ 0`.
theorem dfe_denom_pos (hd : 0 < p.d) (hϕ : 0 ≤ p.ϕ) : 0 < p.d + p.ϕ * vaccProb p.k (-p.α) := by
  have := vaccProb_pos p.k (-p.α)
  positivity

theorem dfe_zero_pos (hA : 0 < p.A) (hd : 0 < p.d) (hϕ : 0 ≤ p.ϕ) : 0 < dfe p 0 := by
  have := dfe_denom_pos hd hϕ
  simp only [dfe, Matrix.cons_val_zero]
  positivity

theorem total_dfe (hd : 0 < p.d) (hϕ : 0 ≤ p.ϕ) : total (dfe p) = p.A / p.d := by
  have := dfe_denom_pos hd hϕ
  simp only [total, dfe, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  field_simp
  ring

theorem dfe_mem_region (hA : 0 < p.A) (hd : 0 < p.d) (hϕ : 0 ≤ p.ϕ) : dfe p ∈ region p := by
  refine ⟨fun i => ?_, (total_dfe hd hϕ).le⟩
  have := dfe_denom_pos hd hϕ
  have := vaccProb_pos p.k (-p.α)
  fin_cases i
  · exact (dfe_zero_pos hA hd hϕ).le
  · exact le_rfl
  · exact le_rfl
  · change 0 ≤ p.ϕ * vaccProb p.k (-p.α) * (p.A / (p.d + p.ϕ * vaccProb p.k (-p.α))) / p.d
    positivity

theorem field_dfe (hd : 0 < p.d) (hϕ : 0 ≤ p.ϕ) : field p (dfe p) = 0 := by
  have hD := dfe_denom_pos (p := p) hd hϕ
  have hpay : payoffAt p (total (dfe p)) (dfe p) = -p.α := by simp [payoffAt, dfe]
  have hinc : incidenceAt p (total (dfe p)) (dfe p) = 0 := by simp [incidenceAt, dfe]
  have h0 : field p (dfe p) 0 = 0 := by
    rw [field_zero_eq, hpay, hinc]
    simp only [dfe, Matrix.cons_val_zero]
    field_simp
    ring
  have h1 : field p (dfe p) 1 = 0 := by simp [field_one_eq, dfe]
  have h2 : field p (dfe p) 2 = 0 := by simp [field_two_eq, dfe]
  have h3 : field p (dfe p) 3 = 0 := by
    rw [field_three_eq, hpay]
    simp only [dfe, Matrix.cons_val_zero, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons]
    field_simp
    ring
  ext i
  fin_cases i
  exacts [h0, h1, h2, h3]

theorem dfe_eq (hd : 0 < p.d) (hϕ : 0 ≤ p.ϕ) :
    dfe p = ![2 * p.A / (2 * p.d + p.ϕ * (1 - tanh (p.k * p.α / 2))), 0, 0,
      p.ϕ * p.A * (1 - tanh (p.k * p.α / 2)) /
        (p.d * (2 * p.d + p.ϕ * (1 - tanh (p.k * p.α / 2))))] := by
  have hD := dfe_denom_pos (p := p) hd hϕ
  rw [vaccProb_neg_eq] at hD
  ext i
  fin_cases i <;> simp [dfe, vaccProb_neg_eq] <;> field_simp

-- `R₀ = β S₀* / ((A / d)^q (r + d))`.
theorem R0_eq_div (p : Params) : R0 p = p.β * dfe p 0 / ((p.A / p.d) ^ p.q * (p.r + p.d)) := by
  have hS : dfe p 0 = 2 * p.A / (2 * p.d + p.ϕ * (1 - tanh (p.k * p.α / 2))) := by
    simp only [dfe, Matrix.cons_val_zero, vaccProb_neg_eq]
    rw [show p.d + p.ϕ * ((1 - tanh (p.k * p.α / 2)) / 2) =
      (2 * p.d + p.ϕ * (1 - tanh (p.k * p.α / 2))) / 2 by ring, div_div_eq_mul_div, mul_comm]
  rw [hS, R0, mul_div_assoc', div_div, mul_comm (2 * p.d + _)]
  ring

-- For `A, d > 0` and `ϕ, β, r ≥ 0`, the next-generation method gives `R₀`: `ρ(F V⁻¹) = R₀`.
theorem ngm_R0_eq (hA : 0 < p.A) (hd : 0 < p.d) (hϕ : 0 ≤ p.ϕ) (hβ : 0 ≤ p.β) (hr : 0 ≤ p.r) :
    MathlibExt.Biology.Epidemiology.NextGenerationMatrix.R0 (ngmF p) (ngmV p) = R0 p := by
  have hS := dfe_zero_pos hA hd hϕ
  have hAd : 0 < p.A / p.d := div_pos hA hd
  rw [ngmF, ngmV, MathlibExt.Biology.Epidemiology.NextGenerationMatrix.R0_smul_one_of_nonneg
    (by positivity) (by linarith), R0_eq_div, div_div]

-- For `A, d > 0` and `ϕ ≥ 0`, `F` is the derivative of the incidence `β S I / N^q` in `I` at `E₀`.
theorem hasDerivAt_incidence_dfe (hd : 0 < p.d) (hϕ : 0 ≤ p.ϕ) (hA : 0 < p.A) :
    HasDerivAt (fun i => incidenceAt p (total (dfe p + Pi.single 1 i)) (dfe p + Pi.single 1 i))
      (ngmF p 0 0) 0 := by
  have hAd : 0 < p.A / p.d := div_pos hA hd
  have htot : ∀ i : ℝ, total (dfe p + Pi.single 1 i) = p.A / p.d + i := by
    intro i
    rw [← total_dfe (p := p) hd hϕ]
    simp [total]
    ring
  have hfun : (fun i => incidenceAt p (total (dfe p + Pi.single 1 i)) (dfe p + Pi.single 1 i)) =
      fun i => p.β * dfe p 0 * i / (p.A / p.d + i) ^ p.q := by
    funext i
    rw [htot, incidenceAt]
    simp [dfe]
  rw [hfun]
  have hden : HasDerivAt (fun i : ℝ => (p.A / p.d + i) ^ p.q)
      (1 * p.q * (p.A / p.d + 0) ^ (p.q - 1)) 0 :=
    ((hasDerivAt_id' (0 : ℝ)).const_add (p.A / p.d)).rpow_const
      (Or.inl (by rw [add_zero]; exact hAd.ne'))
  have hnum : HasDerivAt (fun i : ℝ => p.β * dfe p 0 * i) (p.β * dfe p 0 * 1) 0 :=
    (hasDerivAt_id' (0 : ℝ)).const_mul _
  have h := hnum.fun_div hden (by rw [add_zero]; exact (rpow_pos_of_pos hAd _).ne')
  convert h using 1
  have hq : (p.A / p.d) ^ p.q ≠ 0 := (rpow_pos_of_pos hAd _).ne'
  simp [ngmF]
  field_simp

/-! ### Solutions: the total population and positive invariance -/

variable {T : ℝ} {x : ℝ → Fin 4 → ℝ}

private theorem IsSolutionOn.hasDerivAt_coord (hx : IsSolutionOn p T x) {t : ℝ}
    (ht : t ∈ Icc 0 T) (i : Fin 4) : HasDerivAt (fun s => x s i) (field p (x t) i) t :=
  hasDerivAt_pi.1 (hx t ht) i

-- `N' = A - d N` along a solution on `[0, T]`.
theorem IsSolutionOn.hasDerivAt_total (hx : IsSolutionOn p T x) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivAt (fun s => total (x s)) (p.A - p.d * total (x t)) t := by
  have h := (((hx.hasDerivAt_coord ht 0).add (hx.hasDerivAt_coord ht 1)).add
    (hx.hasDerivAt_coord ht 2)).add (hx.hasDerivAt_coord ht 3)
  rw [show field p (x t) 0 + field p (x t) 1 + field p (x t) 2 + field p (x t) 3 =
    p.A - p.d * total (x t) from sum_fieldAt p _ _] at h
  exact h

-- For `d ≠ 0`, `N(t) = A / d + e^{-d t} (N(0) - A / d)` along a solution on `[0, T]`.
theorem IsSolutionOn.total_eq (hd : p.d ≠ 0) (hx : IsSolutionOn p T x) {t : ℝ}
    (ht : t ∈ Icc 0 T) :
    total (x t) = p.A / p.d + exp (-(p.d * t)) * (total (x 0) - p.A / p.d) := by
  set g : ℝ → ℝ := fun s => (total (x s) - p.A / p.d) * exp (p.d * s) with hg
  have hderiv : ∀ s ∈ Icc 0 T, HasDerivAt g 0 s := by
    intro s hs
    have h1 := (hx.hasDerivAt_total hs).sub_const (p.A / p.d)
    have h2 : HasDerivAt (fun s => exp (p.d * s)) (exp (p.d * s) * p.d) s := by
      simpa using ((hasDerivAt_id s).const_mul p.d).exp
    convert h1.mul h2 using 1
    field_simp
    ring
  have hconst := constant_of_has_deriv_right_zero
    (fun s hs => (hderiv s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hderiv s (Ico_subset_Icc_self hs)).hasDerivWithinAt) t ht
  simp only [hg, mul_zero, exp_zero, mul_one] at hconst
  have he : exp (p.d * t) * exp (-(p.d * t)) = 1 := by rw [← exp_add]; simp
  calc total (x t)
      = p.A / p.d + (total (x t) - p.A / p.d) * (exp (p.d * t) * exp (-(p.d * t))) := by
        rw [he]; ring
    _ = p.A / p.d + exp (-(p.d * t)) * (total (x 0) - p.A / p.d) := by
        rw [← mul_assoc, hconst]; ring

private theorem total_formula_mem {N₀ A d t : ℝ} (ht : 0 ≤ t) (hd : 0 < d) :
    min N₀ (A / d) ≤ A / d + exp (-(d * t)) * (N₀ - A / d) ∧
      A / d + exp (-(d * t)) * (N₀ - A / d) ≤ max N₀ (A / d) := by
  have he0 : 0 < exp (-(d * t)) := exp_pos _
  have he1 : exp (-(d * t)) ≤ 1 := exp_le_one_iff.2 (by nlinarith)
  rcases le_total N₀ (A / d) with h | h
  · rw [min_eq_left h, max_eq_right h]
    constructor <;> nlinarith
  · rw [min_eq_right h, max_eq_left h]
    constructor <;> nlinarith

private theorem IsSolutionOn.total_mem (hd : 0 < p.d) (hx : IsSolutionOn p T x) {t : ℝ}
    (ht : t ∈ Icc 0 T) :
    min (total (x 0)) (p.A / p.d) ≤ total (x t) ∧ total (x t) ≤ max (total (x 0)) (p.A / p.d) := by
  rw [hx.total_eq hd.ne' ht]
  exact total_formula_mem ht.1 hd

-- A barrier on `[0, T]`: if `y` has derivative `y'` on `[0, T]`, `y 0 ≥ 0`, and `-y' t < K (-y t)`
-- whenever `t ∈ [0, T)` and `y t < 0`, then `y ≥ 0` on `[0, T]`.
private theorem nonneg_of_barrier {y y' : ℝ → ℝ} {K : ℝ}
    (hy : ∀ t ∈ Icc 0 T, HasDerivAt y (y' t) t) (h0 : 0 ≤ y 0)
    (hK : ∀ t ∈ Ico 0 T, y t < 0 → -y' t < K * -y t) : ∀ t ∈ Icc 0 T, 0 ≤ y t := by
  intro t ht
  by_contra hneg
  push Not at hneg
  set ε := -y t / (2 * exp (K * t)) with hε_def
  have hε : 0 < ε := div_pos (by linarith) (by positivity)
  have hb := MathlibExt.Analysis.ODE.ComparisonBounds.le_of_lt_on_eq (T := T)
    (f := fun s => -y s) (f' := fun s => -y' s) (B := fun s => ε * exp (K * s))
    (B' := fun s => ε * (exp (K * s) * (K * 1)))
    (fun s hs => (hy s hs).neg)
    (fun s _ => (((hasDerivAt_id s).const_mul K).exp).const_mul ε)
    (by simp only [mul_zero, exp_zero, mul_one]; linarith)
    (fun s hs heq => by
      have hys : y s < 0 := by
        have : 0 < ε * exp (K * s) := by positivity
        linarith
      have := hK s hs hys
      rw [heq] at this
      linarith) t ht
  have hval : ε * exp (K * t) = -y t / 2 := by
    rw [hε_def]
    field_simp
  linarith

private theorem IsSolutionOn.S_nonneg (hA : 0 < p.A) (hx : IsSolutionOn p T x) (h0 : 0 ≤ x 0 0) :
    ∀ t ∈ Icc 0 T, 0 ≤ x t 0 := by
  intro t ht
  have hb := MathlibExt.Analysis.ODE.ComparisonBounds.le_of_lt_on_eq (T := T)
    (f := fun s => -x s 0) (f' := fun s => -field p (x s) 0) (B := fun _ => 0)
    (B' := fun _ => 0) (fun s hs => (hx.hasDerivAt_coord hs 0).neg)
    (fun s _ => hasDerivAt_const s (0 : ℝ)) (by linarith)
    (fun s _ heq => by
      have h : x s 0 = 0 := by linarith
      rw [field_zero_of_eq_zero p h]
      linarith) t ht
  linarith

-- For `A, d > 0`, along a solution on `[0, T]` starting in `ℝ⁴₊`, `S ≤ C N` on `[0, T]` for some
-- `C ≥ 0`. Near a start at the origin this uses `S'(0) = A = N'(0)`.
private theorem IsSolutionOn.exists_S_le (hA : 0 < p.A) (hd : 0 < p.d) (hx : IsSolutionOn p T x)
    (h0 : ∀ i, 0 ≤ x 0 i) : ∃ C, 0 ≤ C ∧ ∀ t ∈ Icc 0 T, x t 0 ≤ C * total (x t) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (fun s hs => (hx.hasDerivAt_coord hs 0).continuousAt.continuousWithinAt :
      ContinuousOn (fun s => x s 0) (Icc 0 T))
  have hSM : ∀ t ∈ Icc 0 T, x t 0 ≤ max M 0 := fun t ht =>
    (le_abs_self _).trans ((hM t ht).trans (le_max_left _ _))
  have hN0 : 0 ≤ total (x 0) := by simp only [total]; linarith [h0 0, h0 1, h0 2, h0 3]
  have hAd : 0 < p.A / p.d := div_pos hA hd
  rcases hN0.eq_or_lt with hz | hpos
  · rcases lt_or_ge T 0 with hT | hT
    · exact ⟨0, le_rfl, fun t ht => absurd (ht.1.trans ht.2) (not_le.2 hT)⟩
    have hx0 : ∀ i, x 0 i = 0 := by
      intro i
      simp only [total] at hz
      fin_cases i <;> simp <;> linarith [h0 0, h0 1, h0 2, h0 3]
    have h0T : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
    have hg : HasDerivAt (fun s => 2 * total (x s) - x s 0)
        (2 * (p.A - p.d * total (x 0)) - field p (x 0) 0) 0 :=
      ((hx.hasDerivAt_total h0T).const_mul 2).sub (hx.hasDerivAt_coord h0T 0)
    rw [← hz, field_zero_of_eq_zero p (hx0 0)] at hg
    have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < slope (fun s => 2 * total (x s) - x s 0) 0 s :=
      ((hasDerivAt_iff_tendsto_slope.1 hg).mono_left
        (nhdsWithin_mono (0 : ℝ) (show Ioi (0 : ℝ) ⊆ {0}ᶜ from fun s hs => ne_of_gt hs))).eventually
        (lt_mem_nhds (by linarith))
    obtain ⟨t₀, ht₀, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
    have ht₀' : (0 : ℝ) < t₀ := ht₀
    have hsmall : ∀ s ∈ Ioo 0 t₀, x s 0 < 2 * total (x s) := by
      intro s hs
      have h := hsub hs
      simp only [slope_def_field, sub_zero] at h
      have h' := (div_pos_iff_of_pos_right hs.1).1 h
      rw [← hz, hx0 0] at h'
      linarith
    set m₁ := p.A / p.d * (1 - exp (-(p.d * (t₀ / 2)))) with hm₁
    have hm₁pos : 0 < m₁ := by
      have : exp (-(p.d * (t₀ / 2))) < 1 := exp_lt_one_iff.2 (by nlinarith)
      have : 0 < 1 - exp (-(p.d * (t₀ / 2))) := by linarith
      positivity
    refine ⟨max 2 (max M 0 / m₁), by positivity, fun t ht => ?_⟩
    have hNt := hx.total_eq hd.ne' ht
    rw [← hz] at hNt
    have hNt0 : 0 ≤ total (x t) := by
      have := (hx.total_mem hd ht).1
      rwa [← hz, min_eq_left hAd.le] at this
    rcases lt_or_ge t t₀ with htt | htt
    · rcases ht.1.eq_or_lt with h | h
      · subst h
        rw [hx0 0, ← hz]
        simp
      · calc x t 0 ≤ 2 * total (x t) := (hsmall t ⟨h, htt⟩).le
          _ ≤ max 2 (max M 0 / m₁) * total (x t) := by gcongr; exact le_max_left _ _
    · have hm : m₁ ≤ total (x t) := by
        rw [hNt, hm₁]
        have : exp (-(p.d * t)) ≤ exp (-(p.d * (t₀ / 2))) :=
          exp_le_exp.2 (by nlinarith)
        nlinarith
      calc x t 0 ≤ max M 0 := hSM t ht
        _ = max M 0 / m₁ * m₁ := by field_simp
        _ ≤ max 2 (max M 0 / m₁) * total (x t) := by
          gcongr
          exact le_max_right _ _
  · set m := min (total (x 0)) (p.A / p.d)
    have hm : 0 < m := lt_min hpos hAd
    refine ⟨max M 0 / m, by positivity, fun t ht => ?_⟩
    calc x t 0 ≤ max M 0 := hSM t ht
      _ = max M 0 / m * m := by field_simp
      _ ≤ max M 0 / m * total (x t) := by
        gcongr
        exact (hx.total_mem hd ht).1

private theorem rpow_le_max_one {y Y a : ℝ} (hy : 0 ≤ y) (hyY : y ≤ Y) (ha0 : 0 ≤ a)
    (ha1 : a ≤ 1) : y ^ a ≤ max 1 Y := by
  rcases le_total y 1 with h | h
  · exact (rpow_le_one hy h ha0).trans (le_max_left _ _)
  · calc y ^ a ≤ y ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le h ha1
      _ = y := rpow_one y
      _ ≤ max 1 Y := hyY.trans (le_max_right _ _)

private theorem IsSolutionOn.I_nonneg (hA : 0 < p.A) (hd : 0 < p.d) (hq0 : 0 ≤ p.q)
    (hq1 : p.q ≤ 1) (hx : IsSolutionOn p T x) (h0 : ∀ i, 0 ≤ x 0 i) :
    ∀ t ∈ Icc 0 T, 0 ≤ x t 1 := by
  have hS := hx.S_nonneg hA (h0 0)
  obtain ⟨C, hC0, hC⟩ := hx.exists_S_le hA hd h0
  have hN0 : 0 ≤ total (x 0) := by simp only [total]; linarith [h0 0, h0 1, h0 2, h0 3]
  have hAd : 0 < p.A / p.d := div_pos hA hd
  set Nmax := max (total (x 0)) (p.A / p.d)
  refine nonneg_of_barrier (K := |p.β| * C * max 1 Nmax + |p.r + p.d| + 1)
    (fun t ht => hx.hasDerivAt_coord ht 1) (h0 1) ?_
  intro s hs hneg
  have hs' := Ico_subset_Icc_self hs
  obtain ⟨hNlo, hNhi⟩ := hx.total_mem hd hs'
  have hNs : 0 ≤ total (x s) := (le_min hN0 hAd.le).trans hNlo
  have hterm : p.β * x s 0 / total (x s) ^ p.q ≤ |p.β| * C * max 1 Nmax := by
    rcases hNs.eq_or_lt with hz | hpos
    · have hS0 : x s 0 = 0 := le_antisymm (by simpa [← hz] using hC s hs') (hS s hs')
      rw [hS0, mul_zero, zero_div]
      positivity
    · calc p.β * x s 0 / total (x s) ^ p.q
          ≤ |p.β| * (C * total (x s)) / total (x s) ^ p.q := by
            refine div_le_div_of_nonneg_right ?_ (rpow_pos_of_pos hpos _).le
            calc p.β * x s 0 ≤ |p.β| * x s 0 :=
                  mul_le_mul_of_nonneg_right (le_abs_self _) (hS s hs')
              _ ≤ |p.β| * (C * total (x s)) :=
                  mul_le_mul_of_nonneg_left (hC s hs') (abs_nonneg _)
        _ = |p.β| * C * total (x s) ^ (1 - p.q) := by
            rw [rpow_sub hpos, rpow_one]
            ring
        _ ≤ |p.β| * C * max 1 Nmax := by
            gcongr
            exact rpow_le_max_one hNs hNhi (by linarith) (by linarith)
  have hc : p.β * x s 0 / total (x s) ^ p.q - (p.r + p.d) <
      |p.β| * C * max 1 Nmax + |p.r + p.d| + 1 := by
    have := neg_abs_le (p.r + p.d)
    linarith
  rw [field_one_eq]
  calc -((p.β * x s 0 / total (x s) ^ p.q - (p.r + p.d)) * x s 1)
      = (p.β * x s 0 / total (x s) ^ p.q - (p.r + p.d)) * -x s 1 := by ring
    _ < _ := mul_lt_mul_of_pos_right hc (by linarith)

private theorem IsSolutionOn.R_nonneg (hd : 0 < p.d) (hr : 0 ≤ p.r) (hx : IsSolutionOn p T x)
    (hI : ∀ t ∈ Icc 0 T, 0 ≤ x t 1) (h0 : 0 ≤ x 0 2) : ∀ t ∈ Icc 0 T, 0 ≤ x t 2 :=
  nonneg_of_barrier (K := 1) (fun t ht => hx.hasDerivAt_coord ht 2) h0 fun s hs hneg => by
    rw [field_two_eq]
    have h1 := mul_nonneg hr (hI s (Ico_subset_Icc_self hs))
    have h2 := mul_neg_of_pos_of_neg hd hneg
    linarith

private theorem IsSolutionOn.V_nonneg (hd : 0 < p.d) (hϕ : 0 ≤ p.ϕ) (hx : IsSolutionOn p T x)
    (hS : ∀ t ∈ Icc 0 T, 0 ≤ x t 0) (h0 : 0 ≤ x 0 3) : ∀ t ∈ Icc 0 T, 0 ≤ x t 3 :=
  nonneg_of_barrier (K := 1) (fun t ht => hx.hasDerivAt_coord ht 3) h0 fun s hs hneg => by
    rw [field_three_eq]
    have h1 : 0 ≤ x s 0 * (p.ϕ * vaccProb p.k (payoffAt p (total (x s)) (x s))) :=
      mul_nonneg (hS s (Ico_subset_Icc_self hs)) (mul_nonneg hϕ (vaccProb_pos _ _).le)
    have h2 := mul_neg_of_pos_of_neg hd hneg
    linarith

-- For `A, d > 0`, `q ∈ [0, 1]` and `r, ϕ ≥ 0`, solutions on `[0, T]` starting in `ℝ⁴₊` stay in
-- `ℝ⁴₊`.
theorem IsSolutionOn.nonneg (hA : 0 < p.A) (hd : 0 < p.d) (hq0 : 0 ≤ p.q) (hq1 : p.q ≤ 1)
    (hr : 0 ≤ p.r) (hϕ : 0 ≤ p.ϕ) (hx : IsSolutionOn p T x) (h0 : ∀ i, 0 ≤ x 0 i) :
    ∀ t ∈ Icc 0 T, ∀ i, 0 ≤ x t i := by
  have hS := hx.S_nonneg hA (h0 0)
  have hI := hx.I_nonneg hA hd hq0 hq1 h0
  have hR := hx.R_nonneg hd hr hI (h0 2)
  have hV := hx.V_nonneg hd hϕ hS (h0 3)
  intro t ht i
  fin_cases i
  exacts [hS t ht, hI t ht, hR t ht, hV t ht]

-- For `A, d > 0`, `q ∈ [0, 1]` and `r, ϕ ≥ 0`, solutions on `[0, T]` starting in `Γ` stay in `Γ`.
theorem IsSolutionOn.mem_region (hA : 0 < p.A) (hd : 0 < p.d) (hq0 : 0 ≤ p.q) (hq1 : p.q ≤ 1)
    (hr : 0 ≤ p.r) (hϕ : 0 ≤ p.ϕ) (hx : IsSolutionOn p T x) (h0 : x 0 ∈ region p) :
    ∀ t ∈ Icc 0 T, x t ∈ region p := by
  intro t ht
  refine ⟨hx.nonneg hA hd hq0 hq1 hr hϕ h0.1 t ht, ?_⟩
  have := (hx.total_mem hd ht).2
  rwa [max_eq_right h0.2] at this

private theorem infDist_region_le (hA : 0 < p.A) (hd : 0 < p.d) {y : Fin 4 → ℝ}
    (hy : ∀ i, 0 ≤ y i) : Metric.infDist y (region p) ≤ max 0 (total y - p.A / p.d) := by
  have hAd : 0 < p.A / p.d := div_pos hA hd
  rcases le_or_gt (total y) (p.A / p.d) with h | h
  · rw [Metric.infDist_zero_of_mem (show y ∈ region p from ⟨hy, h⟩)]
    exact le_max_left _ _
  · set N := total y with hN
    have hNpos : 0 < N := hAd.trans h
    set c := p.A / p.d / N with hc
    have hc0 : 0 ≤ c := by positivity
    have hc1 : c ≤ 1 := (div_le_one hNpos).2 h.le
    have hz : c • y ∈ region p := by
      change (∀ i, 0 ≤ (c • y) i) ∧ total (c • y) ≤ p.A / p.d
      refine ⟨fun i => mul_nonneg hc0 (hy i), ?_⟩
      have : total (c • y) = c * N := by
        simp only [total, hN, Pi.smul_apply, smul_eq_mul]
        ring
      rw [this, hc]
      field_simp
      rfl
    have hnorm : ‖y‖ ≤ N := by
      refine (pi_norm_le_iff_of_nonneg hNpos.le).2 fun i => ?_
      rw [Real.norm_of_nonneg (hy i)]
      simp only [hN, total]
      fin_cases i <;> simp <;> linarith [hy 0, hy 1, hy 2, hy 3]
    calc Metric.infDist y (region p) ≤ dist y (c • y) := Metric.infDist_le_dist_of_mem hz
      _ = (1 - c) * ‖y‖ := by
        rw [dist_eq_norm, show y - c • y = (1 - c) • y by rw [sub_smul, one_smul], norm_smul,
          Real.norm_of_nonneg (by linarith)]
      _ ≤ (1 - c) * N := mul_le_mul_of_nonneg_left hnorm (by linarith)
      _ = N - p.A / p.d := by rw [hc]; field_simp
      _ ≤ max 0 (N - p.A / p.d) := le_max_right _ _

-- For `A, d > 0`, `q ∈ [0, 1]` and `r, ϕ ≥ 0`, the distance to `Γ` of every forward solution
-- starting in `ℝ⁴₊` tends to `0`.
theorem IsSolution.tendsto_infDist_region (hA : 0 < p.A) (hd : 0 < p.d) (hq0 : 0 ≤ p.q)
    (hq1 : p.q ≤ 1) (hr : 0 ≤ p.r) (hϕ : 0 ≤ p.ϕ) (hx : IsSolution p x) (h0 : ∀ i, 0 ≤ x 0 i) :
    Tendsto (fun t => Metric.infDist (x t) (region p)) atTop (𝓝 0) := by
  have hon : ∀ t, IsSolutionOn p t x := fun t s hs => hx s hs.1
  have hbound : ∀ t, 0 ≤ t → Metric.infDist (x t) (region p) ≤
      max 0 (exp (-(p.d * t)) * (total (x 0) - p.A / p.d)) := by
    intro t ht
    have hmem : t ∈ Icc 0 t := ⟨ht, le_rfl⟩
    have := infDist_region_le hA hd ((hon t).nonneg hA hd hq0 hq1 hr hϕ h0 t hmem)
    rwa [(hon t).total_eq hd.ne' hmem, add_sub_cancel_left] at this
  have hexp : Tendsto (fun t => exp (-(p.d * t))) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hd))
  have hlim : Tendsto (fun t => max 0 (exp (-(p.d * t)) * (total (x 0) - p.A / p.d))) atTop
      (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (0 : ℝ))).max
      (hexp.mul_const (total (x 0) - p.A / p.d))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun t => Metric.infDist_nonneg) ?_
  filter_upwards [eventually_ge_atTop 0] with t ht using hbound t ht

/-! ### The Jacobian -/

-- The infection coefficient `β / N^q` at the state `y`.
private noncomputable def infl (p : Params) (y : Fin 4 → ℝ) : ℝ := p.β * (total y ^ p.q)⁻¹

-- The smoothed best response `s(W)` at the state `y`.
private noncomputable def sig (p : Params) (y : Fin 4 → ℝ) : ℝ :=
  vaccProb p.k (payoffAt p (total y) y)

-- The derivative `k s (1 - s)` of `W ↦ s(W)` at the state `y`.
private noncomputable def sig' (p : Params) (y : Fin 4 → ℝ) : ℝ := p.k * (sig p y * (1 - sig p y))

-- The derivative of `β / N^q` in `N` at the state `y`, when `N > 0`.
private noncomputable def dinfl (p : Params) (y : Fin 4 → ℝ) : ℝ :=
  p.β * (-((total y ^ p.q) ^ 2)⁻¹ * (p.q * total y ^ (p.q - 1)))

-- The `4 × 4` pattern of the Jacobian: rows `S, I, R, V`, with the derivative in the total `N`
-- (`n₀, n₁, 0, n₃`) added to every entry of its row.
private def patMat (a b c e r d f g n₀ n₁ n₃ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![a + n₀, b + n₀, n₀, n₀; c + n₁, e + n₁, n₁, n₁; 0, r, -d, 0; f + n₃, g + n₃, n₃, -d + n₃]

-- The Jacobian of the vector field at a state `y` with `N > 0` (`hasFDerivAt_field`); the formula
-- is defined at every state.
private noncomputable def jac (p : Params) (y : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  patMat (-(infl p y * y 1) - p.d - p.ϕ * sig p y)
    (-(infl p y * y 0) - y 0 * (p.ϕ * (sig' p y * infl p y)))
    (infl p y * y 1) (infl p y * y 0 - (p.r + p.d)) p.r p.d (p.ϕ * sig p y)
    (y 0 * (p.ϕ * (sig' p y * infl p y)))
    (-(dinfl p y * y 0 * y 1) - y 0 * (p.ϕ * (sig' p y * (dinfl p y * y 1))))
    (dinfl p y * y 0 * y 1) (y 0 * (p.ϕ * (sig' p y * (dinfl p y * y 1))))

private theorem hasFDerivAt_field (p : Params) {y : Fin 4 → ℝ} (hy : 0 < total y) :
    HasFDerivAt (field p) (LinearMap.toContinuousLinearMap (Matrix.toLin' (jac p y))) y := by
  have hq0 : total y ^ p.q ≠ 0 := (rpow_pos_of_pos hy _).ne'
  have hP : ∀ i : Fin 4, HasFDerivAt (fun z : Fin 4 → ℝ => z i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i) y :=
    fun i => hasFDerivAt_apply i y
  have hN : HasFDerivAt total _ y := (((hP 0).add (hP 1)).add (hP 2)).add (hP 3)
  have hinv := (hasDerivAt_inv hq0).comp_hasFDerivAt y (hN.rpow_const (p := p.q) (Or.inl hy.ne'))
  have hinc := (((hP 0).const_mul p.β).mul (hP 1)).mul hinv
  have hpay := (((hP 1).const_mul p.β).mul hinv).sub_const p.α
  have hvac := ((hasDerivAt_sigmoid (p.k * (p.β * y 1 * (total y ^ p.q)⁻¹ - p.α))).comp_hasFDerivAt
    y (hpay.const_mul p.k)).const_mul p.ϕ
  rw [hasFDerivAt_pi']
  intro i
  fin_cases i
  · have h := (((hasFDerivAt_const p.A y).sub hinc).sub ((hP 0).const_mul p.d)).sub
      ((hP 0).mul hvac)
    refine (h.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
    · ext v
      simp [jac, patMat, infl, sig, sig', dinfl, payoffAt, vaccProb, Matrix.toLin'_apply,
        dotProduct, Fin.sum_univ_four, div_eq_mul_inv]
      ring
    · simp [field, fieldAt, incidenceAt, payoffAt, vaccProb, div_eq_mul_inv]
  · have h := hinc.sub ((hP 1).const_mul (p.r + p.d))
    refine (h.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
    · ext v
      simp [jac, patMat, infl, sig, sig', dinfl, payoffAt, vaccProb, Matrix.toLin'_apply,
        dotProduct, Fin.sum_univ_four, div_eq_mul_inv]
      ring
    · simp [field, fieldAt, incidenceAt, div_eq_mul_inv]
  · have h := ((hP 1).const_mul p.r).sub ((hP 2).const_mul p.d)
    refine (h.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
    · ext v
      simp [jac, patMat, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_four]
      ring
    · simp [field, fieldAt]
  · have h := ((hP 0).mul hvac).sub ((hP 3).const_mul p.d)
    refine (h.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
    · ext v
      simp [jac, patMat, infl, sig, sig', dinfl, payoffAt, vaccProb, Matrix.toLin'_apply,
        dotProduct, Fin.sum_univ_four, div_eq_mul_inv]
      ring
    · simp [field, fieldAt, payoffAt, vaccProb, div_eq_mul_inv]

private theorem contDiffAt_field (p : Params) {y : Fin 4 → ℝ} (hy : 0 < total y) :
    ContDiffAt ℝ 1 (field p) y := by
  have hc : ∀ i : Fin 4, ContDiffAt ℝ 1 (fun z : Fin 4 → ℝ => z i) y :=
    fun i => contDiffAt_apply ℝ (fun _ : Fin 4 => ℝ) i y
  have hN : ContDiffAt ℝ 1 total y := (((hc 0).add (hc 1)).add (hc 2)).add (hc 3)
  have hpow : ContDiffAt ℝ 1 (fun z => total z ^ p.q) y := hN.rpow_const_of_ne hy.ne'
  have hpow0 : total y ^ p.q ≠ 0 := (rpow_pos_of_pos hy _).ne'
  have hinc : ContDiffAt ℝ 1 (fun z => incidenceAt p (total z) z) y :=
    ((contDiffAt_const.mul (hc 0)).mul (hc 1)).div hpow hpow0
  have hpay : ContDiffAt ℝ 1 (fun z => payoffAt p (total z) z) y :=
    ((contDiffAt_const.mul (hc 1)).div hpow hpow0).sub contDiffAt_const
  have hvac : ContDiffAt ℝ 1 (fun z => vaccProb p.k (payoffAt p (total z) z)) y :=
    (contDiff_sigmoid.of_le le_top).contDiffAt.comp y (contDiffAt_const.mul hpay)
  rw [contDiffAt_pi]
  intro i
  fin_cases i
  · exact ((contDiffAt_const.sub hinc).sub (contDiffAt_const.mul (hc 0))).sub
      ((hc 0).mul (contDiffAt_const.mul hvac))
  · exact hinc.sub (contDiffAt_const.mul (hc 1))
  · exact (contDiffAt_const.mul (hc 1)).sub (contDiffAt_const.mul (hc 2))
  · exact ((hc 0).mul (contDiffAt_const.mul hvac)).sub (contDiffAt_const.mul (hc 3))

/-! ### A Hurwitz criterion for the Jacobian -/

-- A matrix of the pattern `patMat` whose columns add up to `-d < 0` (`a + c + f = -d`,
-- `b + e + r + g = -d` and `n₀ + n₁ + n₃ = 0`) is Hurwitz when `a + e < 0` and `a e - b c > 0`.
private theorem isHurwitz_patMat {a b c e r d f g n₀ n₁ n₃ : ℝ} (hd : 0 < d)
    (hc0 : a + c + f = -d) (hc1 : b + e + r + g = -d) (hn : n₀ + n₁ + n₃ = 0)
    (htr : a + e < 0) (hdet : 0 < a * e - b * c) :
    (patMat a b c e r d f g n₀ n₁ n₃).IsHurwitz := by
  intro μ hμ
  by_contra hre
  push Not at hre
  apply spectrum.mem_iff.mp hμ
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro v w hvw
  rw [← sub_eq_zero, ← Matrix.mulVec_sub] at hvw
  set u := v - w with hu
  rw [← sub_eq_zero]
  have e0 : (μ - (↑a + ↑n₀)) * u 0 + (-↑n₀ + -↑b) * u 1 + -(↑n₀ * u 2) + -(↑n₀ * u 3) = 0 := by
    simpa [patMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      Matrix.algebraMap_matrix_apply] using congrFun hvw 0
  have e1 : (-↑n₁ + -↑c) * u 0 + (μ - (↑e + ↑n₁)) * u 1 + -(↑n₁ * u 2) + -(↑n₁ * u 3) = 0 := by
    simpa [patMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      Matrix.algebraMap_matrix_apply] using congrFun hvw 1
  have e2 : -(↑r * u 1) + (μ + ↑d) * u 2 = 0 := by
    simpa [patMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      Matrix.algebraMap_matrix_apply] using congrFun hvw 2
  have e3 : (-↑n₃ + -↑f) * u 0 + (-↑n₃ + -↑g) * u 1 + -(↑n₃ * u 2) +
      (μ - (-↑d + ↑n₃)) * u 3 = 0 := by
    simpa [patMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      Matrix.algebraMap_matrix_apply] using congrFun hvw 3
  have hc0' : (a : ℂ) + c + f = -d := by exact_mod_cast hc0
  have hc1' : (b : ℂ) + e + r + g = -d := by exact_mod_cast hc1
  have hn' : (n₀ : ℂ) + n₁ + n₃ = 0 := by exact_mod_cast hn
  have hμd : μ + d ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hsum : (μ + d) * (u 0 + u 1 + u 2 + u 3) = 0 := by
    linear_combination e0 + e1 + e2 + e3 + u 0 * hc0' + u 1 * hc1' +
      (u 0 + u 1 + u 2 + u 3) * hn'
  have hsum0 : u 0 + u 1 + u 2 + u 3 = 0 := (mul_eq_zero.1 hsum).resolve_left hμd
  have e0' : (μ - a) * u 0 - b * u 1 = 0 := by linear_combination e0 + (n₀ : ℂ) * hsum0
  have e1' : -(c * u 0) + (μ - e) * u 1 = 0 := by linear_combination e1 + (n₁ : ℂ) * hsum0
  have hP0 : (μ ^ 2 - (a + e) * μ + (a * e - b * c)) * u 0 = 0 := by
    linear_combination (μ - e) * e0' + (b : ℂ) * e1'
  have hP1 : (μ ^ 2 - (a + e) * μ + (a * e - b * c)) * u 1 = 0 := by
    linear_combination (c : ℂ) * e0' + (μ - a) * e1'
  have hPne : μ ^ 2 - (a + e) * μ + (a * e - b * c) ≠ 0 := by
    intro hP
    have hq := (Polynomial.isHurwitz_monicQuadratic_iff (-(a + e)) (a * e - b * c)).2
      ⟨by linarith, hdet⟩
    have := hq μ (by simp; linear_combination hP)
    linarith
  have hu0 : u 0 = 0 := (mul_eq_zero.1 hP0).resolve_left hPne
  have hu1 : u 1 = 0 := (mul_eq_zero.1 hP1).resolve_left hPne
  have hu2 : u 2 = 0 := by
    have : (μ + d) * u 2 = 0 := by linear_combination e2 + (r : ℂ) * hu1
    exact (mul_eq_zero.1 this).resolve_left hμd
  have hu3 : u 3 = 0 := by linear_combination hsum0 - hu0 - hu1 - hu2
  funext i
  fin_cases i
  exacts [hu0, hu1, hu2, hu3]

-- For `d > 0`, the Jacobian is Hurwitz when its `(S, I)` block with `N` frozen has negative trace
-- and positive determinant; its other two eigenvalues are `-d`, from the row of `R` and from the
-- direction of `N`.
private theorem jac_isHurwitz (p : Params) (y : Fin 4 → ℝ) (hd : 0 < p.d)
    (htr : (-(infl p y * y 1) - p.d - p.ϕ * sig p y) + (infl p y * y 0 - (p.r + p.d)) < 0)
    (hdet : 0 < (-(infl p y * y 1) - p.d - p.ϕ * sig p y) * (infl p y * y 0 - (p.r + p.d)) -
      (-(infl p y * y 0) - y 0 * (p.ϕ * (sig' p y * infl p y))) * (infl p y * y 1)) :
    (jac p y).IsHurwitz :=
  isHurwitz_patMat hd (by ring) (by ring) (by ring) htr hdet

/-! ### Local stability with existence of solutions -/

-- Lyapunov's indirect method with existence: at a zero `E` of a field that is `C¹` near `E`, with
-- Hurwitz Jacobian `J` at `E`, initial states near `E` have forward solutions, and all forward
-- solutions from them decay to `E` exponentially. A Lipschitz extension of the field off a ball
-- gives the solutions.
private theorem exists_solution_decay {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → ι → ℝ} {E : ι → ℝ} {J : Matrix ι ι ℝ} (hfE : f E = 0)
    (hfJ : HasFDerivAt f (LinearMap.toContinuousLinearMap (Matrix.toLin' J)) E)
    (hJ : J.IsHurwitz) (hC : ContDiffAt ℝ 1 f E) :
    ∃ δ C μ : ℝ, 0 < δ ∧ 0 < C ∧ 0 < μ ∧ ∀ x₀ : ι → ℝ, ‖x₀ - E‖ < δ →
      (∃ x : ℝ → ι → ℝ, x 0 = x₀ ∧ ∀ t, 0 ≤ t → HasDerivAt x (f (x t)) t) ∧
      ∀ x : ℝ → ι → ℝ, (∀ t, 0 ≤ t → HasDerivAt x (f (x t)) t) → x 0 = x₀ →
        ∀ t, 0 ≤ t → ‖x t - E‖ ≤ C * exp (-(μ * t)) * ‖x₀ - E‖ := by
  obtain ⟨K, U, hU, hLip⟩ := hC.exists_lipschitzOnWith
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 hU
  have hρ2 : 0 < ρ / 2 := by linarith
  have hsub : Metric.closedBall E (ρ / 2) ⊆ U :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball
  obtain ⟨g, hgLip, hgEq⟩ := (hLip.mono hsub).extend_pi
  have hgE : g E = 0 := by rw [← hgEq (Metric.mem_closedBall_self hρ2.le), hfE]
  have hfg : f =ᶠ[𝓝 E] g := by
    filter_upwards [Metric.closedBall_mem_nhds E hρ2] with z hz using hgEq hz
  have hgJ : HasFDerivAt g (LinearMap.toContinuousLinearMap (Matrix.toLin' J)) E :=
    hfJ.congr_of_eventuallyEq hfg.symm
  obtain ⟨δ₁, C₁, μ₁, hδ₁, hC₁, hμ₁, hdec₁⟩ :=
    MathlibExt.Analysis.ODE.LinearizedStability.globalSolution_decay_of_hasFDerivAt hgE hgJ hJ
  obtain ⟨δ₂, C₂, μ₂, hδ₂, hC₂, hμ₂, hdec₂⟩ :=
    MathlibExt.Analysis.ODE.LinearizedStability.globalSolution_decay_of_hasFDerivAt hfE hfJ hJ
  refine ⟨min (min δ₁ δ₂) (ρ / 2 / (C₁ + 1)), C₂, μ₂, by positivity, hC₂, hμ₂,
    fun x₀ hx₀ => ⟨?_, ?_⟩⟩
  · obtain ⟨x, hx, -⟩ :=
      MathlibExt.Analysis.ODE.MaximalSolutionWanted.ode_global_exists_of_global_lipschitz
        (fun _ => g) 0 x₀ K (hgLip.continuous.comp continuous_snd) (fun _ => hgLip)
    refine ⟨x, hx.1, fun t ht => ?_⟩
    have hlt1 : ‖x 0 - E‖ < δ₁ := by
      rw [hx.1]
      exact hx₀.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hdec := hdec₁ x (fun s _ => hx.2 s) hlt1 t ht
    have h3 : ‖x₀ - E‖ < ρ / 2 / (C₁ + 1) := hx₀.trans_le (min_le_right _ _)
    have hin : x t ∈ Metric.closedBall E (ρ / 2) := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hexp : exp (-(μ₁ * t)) ≤ 1 := exp_le_one_iff.2 (by nlinarith)
      have h4 : (C₁ + 1) * ‖x₀ - E‖ ≤ ρ / 2 := by
        rw [lt_div_iff₀ (by linarith)] at h3
        linarith
      calc ‖x t - E‖ ≤ C₁ * exp (-(μ₁ * t)) * ‖x 0 - E‖ := hdec
        _ ≤ C₁ * 1 * ‖x₀ - E‖ := by rw [hx.1]; gcongr
        _ ≤ ρ / 2 := by nlinarith [norm_nonneg (x₀ - E)]
    have := hx.2 t
    rwa [← hgEq hin] at this
  · intro x hx h0 t ht
    have hlt2 : ‖x 0 - E‖ < δ₂ := by
      rw [h0]
      exact hx₀.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    simpa [h0] using hdec₂ x hx hlt2 t ht

-- The same for the SIRV field at an equilibrium `E` with `N > 0` and Hurwitz Jacobian.
private theorem locallyStable_of_isHurwitz {E : Fin 4 → ℝ} (hE : 0 < total E)
    (hfE : field p E = 0) (hJ : (jac p E).IsHurwitz) :
    ∃ δ C μ : ℝ, 0 < δ ∧ 0 < C ∧ 0 < μ ∧ ∀ x₀ : Fin 4 → ℝ, ‖x₀ - E‖ < δ →
      (∃ x, x 0 = x₀ ∧ IsSolution p x) ∧
      ∀ x, IsSolution p x → x 0 = x₀ → ∀ t, 0 ≤ t → ‖x t - E‖ ≤ C * exp (-(μ * t)) * ‖x₀ - E‖ :=
  exists_solution_decay hfE (hasFDerivAt_field p hE) hJ (contDiffAt_field p hE)

/-! ### Global solutions on the invariant face `N = A / d` -/

private theorem continuous_total : Continuous total := by
  unfold total
  fun_prop

private theorem isCompact_region_inter :
    IsCompact (region p ∩ {y | total y = p.A / p.d}) := by
  have hclosed : IsClosed (region p ∩ {y | total y = p.A / p.d}) := by
    refine IsClosed.inter ?_ (isClosed_eq continuous_total continuous_const)
    simp only [region, ofPred_and, ofPred_forall]
    exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_le continuous_total continuous_const)
  refine (isCompact_univ_pi fun _ =>
    isCompact_Icc (a := (0 : ℝ)) (b := p.A / p.d)).of_isClosed_subset hclosed ?_
  rintro y ⟨⟨hy, -⟩, hN⟩ i -
  have hN' : y 0 + y 1 + y 2 + y 3 = p.A / p.d := hN
  refine ⟨hy i, ?_⟩
  fin_cases i <;> simp <;> linarith [hy 0, hy 1, hy 2, hy 3]

-- For `A, d > 0`, `q ∈ [0, 1]` and `r, ϕ ≥ 0`, every state of `Γ` with `N = A / d` is the initial
-- state of a forward solution, which keeps `N = A / d` and stays in `Γ`.
private theorem exists_solution_of_total_eq (hA : 0 < p.A) (hd : 0 < p.d) (hq0 : 0 ≤ p.q)
    (hq1 : p.q ≤ 1) (hr : 0 ≤ p.r) (hϕ : 0 ≤ p.ϕ) {x₀ : Fin 4 → ℝ} (hx₀ : x₀ ∈ region p)
    (hN : total x₀ = p.A / p.d) :
    ∃ x, x 0 = x₀ ∧ IsSolution p x ∧ ∀ t, 0 ≤ t → x t ∈ region p ∧ total (x t) = p.A / p.d := by
  have hAd : 0 < p.A / p.d := div_pos hA hd
  set U : Set (ℝ × (Fin 4 → ℝ)) := univ ×ˢ {y | p.A / p.d / 2 < total y} with hU
  have hUo : IsOpen U := isOpen_univ.prod (isOpen_lt continuous_const continuous_total)
  have hpos : ∀ q ∈ U, 0 < total q.2 := fun q hq => by
    have : p.A / p.d / 2 < total q.2 := hq.2
    linarith
  have hmem : ((0 : ℝ), x₀) ∈ U := by
    refine ⟨trivial, ?_⟩
    change p.A / p.d / 2 < total x₀
    rw [hN]
    linarith
  have hcont : ContinuousOn (fun q : ℝ × (Fin 4 → ℝ) => field p q.2) U := fun q hq =>
    ((contDiffAt_field p (hpos q hq)).continuousAt.comp
      continuous_snd.continuousAt).continuousWithinAt
  have hlip : ∀ q ∈ U, ∃ C : NNReal, ∃ s ∈ 𝓝 q, ∀ t : ℝ, ∀ y z : Fin 4 → ℝ,
      (t, y) ∈ s ∩ U → (t, z) ∈ s ∩ U → dist (field p y) (field p z) ≤ C * dist y z := by
    intro q hq
    obtain ⟨K, V, hV, hKV⟩ := (contDiffAt_field p (hpos q hq)).exists_lipschitzOnWith
    refine ⟨K, univ ×ˢ V, prod_mem_nhds univ_mem hV, fun t y z hy hz => ?_⟩
    exact hKV.dist_le_mul y hy.1.2 z hz.1.2
  obtain ⟨I, x, hx0, -, h0I, hIconn, hsol, hexit⟩ :=
    MathlibExt.Analysis.ODE.MaximalSolutionWanted.ode_maximal_solution_exit_compact U
      (fun q => field p q.2) 0 x₀ hUo hmem hcont hlip
  have hon : ∀ T ∈ I, IsSolutionOn p T x := fun T hT t ht =>
    (hsol t (hIconn 0 h0I T hT ht)).2
  have hinv : ∀ T ∈ I, ∀ t ∈ Icc 0 T, x t ∈ region p ∧ total (x t) = p.A / p.d := by
    intro T hT t ht
    refine ⟨(hon T hT).mem_region hA hd hq0 hq1 hr hϕ (hx0 ▸ hx₀) t ht, ?_⟩
    rw [(hon T hT).total_eq hd.ne' ht, hx0, hN]
    ring
  have hI : ∀ T, 0 ≤ T → T ∈ I := by
    by_contra hcon
    push Not at hcon
    obtain ⟨T, hT0, hTI⟩ := hcon
    have hlt : ∀ s ∈ I, s < T := by
      intro s hs
      by_contra hge
      push Not at hge
      exact hTI (hIconn 0 h0I s hs ⟨hT0, hge⟩)
    obtain ⟨⟨c, hcI, hc⟩, -⟩ := hexit (Icc 0 T ×ˢ (region p ∩ {y | total y = p.A / p.d}))
      (isCompact_Icc.prod isCompact_region_inter) (fun q hq => by
        refine ⟨trivial, ?_⟩
        change p.A / p.d / 2 < total q.2
        rw [hq.2.2]
        linarith)
    have hsI : max c 0 ∈ I := by
      rcases le_total c 0 with h | h
      · rwa [max_eq_right h]
      · rwa [max_eq_left h]
    have hs0 : 0 ≤ max c 0 := le_max_right _ _
    exact hc (max c 0) hsI (le_max_left _ _)
      ⟨⟨hs0, (hlt _ hsI).le⟩, hinv _ hsI (max c 0) ⟨hs0, le_rfl⟩⟩
  exact ⟨x, hx0, fun t ht => (hsol t (hI t ht)).2, fun t ht => hinv t (hI t ht) t ⟨ht, le_rfl⟩⟩

/-! ### Theorem 1: the disease-free equilibrium -/

-- For `d > 0`, every equilibrium has `N = A / d`.
theorem total_eq_of_field_eq_zero (hd : 0 < p.d) {y : Fin 4 → ℝ} (hy : field p y = 0) :
    total y = p.A / p.d := by
  have h := sum_fieldAt p (total y) y
  have h' : fieldAt p (total y) y 0 + fieldAt p (total y) y 1 + fieldAt p (total y) y 2 +
      fieldAt p (total y) y 3 = 0 := by
    change field p y 0 + field p y 1 + field p y 2 + field p y 3 = 0
    simp [hy]
  rw [h'] at h
  field_simp
  linarith

-- For `d > 0` and `ϕ ≥ 0`, every equilibrium with `I = 0` is `E₀`.
private theorem eq_dfe_of_infected_eq_zero (hd : 0 < p.d) (hϕ : 0 ≤ p.ϕ) {y : Fin 4 → ℝ}
    (hy : field p y = 0) (hI : y 1 = 0) : y = dfe p := by
  have hN := total_eq_of_field_eq_zero hd hy
  have hD := dfe_denom_pos (p := p) hd hϕ
  have h0 : field p y 0 = 0 := by rw [hy]; rfl
  have h2 : field p y 2 = 0 := by rw [hy]; rfl
  have h3 : field p y 3 = 0 := by rw [hy]; rfl
  rw [field_zero_eq, hN] at h0
  rw [field_two_eq] at h2
  rw [field_three_eq, hN] at h3
  have hpay : payoffAt p (p.A / p.d) y = -p.α := by simp [payoffAt, hI]
  have hinc : incidenceAt p (p.A / p.d) y = 0 := by simp [incidenceAt, hI]
  rw [hpay, hinc] at h0
  rw [hpay] at h3
  have hy2 : y 2 = 0 := by
    rw [hI] at h2
    have : p.d * y 2 = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left hd.ne'
  have hy0 : y 0 = p.A / (p.d + p.ϕ * vaccProb p.k (-p.α)) := by
    field_simp
    linarith
  ext i
  fin_cases i
  · simpa [dfe] using hy0
  · simpa [dfe] using hI
  · simpa [dfe] using hy2
  · simp only [dfe, Fin.reduceFinMk, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons]
    rw [← hy0]
    field_simp
    linarith

-- For `A, d > 0` and `k, ϕ, β, r ≥ 0`, if `R₀ ≤ 1`, the only equilibrium in `Γ` is `E₀`.
private theorem eq_dfe_of_field_eq_zero (hA : 0 < p.A) (hd : 0 < p.d) (hk : 0 ≤ p.k)
    (hϕ : 0 ≤ p.ϕ) (hβ : 0 ≤ p.β) (hr : 0 ≤ p.r) (hR : R0 p ≤ 1) {y : Fin 4 → ℝ}
    (hyΓ : y ∈ region p) (hy : field p y = 0) : y = dfe p := by
  rcases (hyΓ.1 1).eq_or_lt with hI | hI
  · exact eq_dfe_of_infected_eq_zero hd hϕ hy hI.symm
  · -- an endemic equilibrium would force `R₀ > 1`
    have hN := total_eq_of_field_eq_zero hd hy
    have hAd : 0 < p.A / p.d := div_pos hA hd
    have hQ : 0 < (p.A / p.d) ^ p.q := rpow_pos_of_pos hAd _
    have hD := dfe_denom_pos (p := p) hd hϕ
    have h0 : field p y 0 = 0 := by rw [hy]; rfl
    have h1 : field p y 1 = 0 := by rw [hy]; rfl
    rw [field_zero_eq, hN] at h0
    rw [field_one_eq, hN] at h1
    exfalso
    have hc : p.β * y 0 / (p.A / p.d) ^ p.q = p.r + p.d := by
      have := (mul_eq_zero.1 h1).resolve_right hI.ne'
      linarith
    have hrd : 0 < p.r + p.d := by linarith
    have hy0 : 0 ≤ y 0 := hyΓ.1 0
    have hβpos : 0 < p.β := by
      rcases hβ.eq_or_lt with h | h
      · rw [← h] at hc; simp at hc; linarith
      · exact h
    have hσ : vaccProb p.k (-p.α) ≤ vaccProb p.k (payoffAt p (p.A / p.d) y) := by
      apply vaccProb_mono hk
      simp only [payoffAt]
      have : 0 ≤ p.β * y 1 / (p.A / p.d) ^ p.q := by have := hI.le; positivity
      linarith
    have hinc : incidenceAt p (p.A / p.d) y = (p.r + p.d) * y 1 := by
      rw [incidenceAt, ← hc]
      ring
    rw [hinc] at h0
    -- `A = (r + d) I + y₀ (d + ϕ s) > y₀ (d + ϕ s(-α))`
    have hlt : y 0 * (p.d + p.ϕ * vaccProb p.k (-p.α)) < p.A := by
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hσ hϕ) hy0
      nlinarith [mul_pos hrd hI]
    have hy0lt : y 0 < dfe p 0 := by
      simp only [dfe, Matrix.cons_val_zero]
      rw [lt_div_iff₀ hD]
      exact hlt
    have : 1 < R0 p := by
      rw [R0_eq_div, lt_div_iff₀ (by positivity), one_mul]
      calc (p.A / p.d) ^ p.q * (p.r + p.d) = p.β * y 0 := by
            rw [← hc]; field_simp
        _ < p.β * dfe p 0 := mul_lt_mul_of_pos_left hy0lt hβpos
    linarith

-- For `A, d > 0` and `ϕ, β, r ≥ 0`, `F - V < 0` when `R₀ < 1`, by the threshold theorem of the
-- next-generation method.
private theorem ngm_sub_neg (hA : 0 < p.A) (hd : 0 < p.d) (hϕ : 0 ≤ p.ϕ) (hβ : 0 ≤ p.β)
    (hr : 0 ≤ p.r) (hR : R0 p < 1) :
    p.β * dfe p 0 / (p.A / p.d) ^ p.q - (p.r + p.d) < 0 := by
  have hS := dfe_zero_pos hA hd hϕ
  have hAd : 0 < p.A / p.d := div_pos hA hd
  have hF : 0 ≤ p.β * dfe p 0 / (p.A / p.d) ^ p.q := by positivity
  have hR' : MathlibExt.Biology.Epidemiology.NextGenerationMatrix.R0 (ngmF p) (ngmV p) < 1 := by
    rw [ngm_R0_eq hA hd hϕ hβ hr]
    exact hR
  have hH := (MathlibExt.Biology.Epidemiology.NextGenerationMatrix.isHurwitz_sub_iff_R0_lt_one
    (MathlibExt.Biology.Epidemiology.NextGenerationMatrix.smul_one_nonneg hF)
    (Matrix.isNonsingularMMatrix_smul_one (show 0 < p.r + p.d by linarith))).2 hR'
  have hmem : ((p.β * dfe p 0 / (p.A / p.d) ^ p.q - (p.r + p.d) : ℝ) : ℂ) ∈
      spectrum ℂ (((p.β * dfe p 0 / (p.A / p.d) ^ p.q) • (1 : Matrix (Fin 1) (Fin 1) ℝ) -
        (p.r + p.d) • 1).map (algebraMap ℝ ℂ)) := by
    rw [← sub_smul, Matrix.spectrum_smul_one]
    rfl
  simpa using hH _ hmem

-- For `A, d > 0` and `ϕ, β, r ≥ 0`, `E₀` is locally exponentially stable when `R₀ < 1`.
private theorem dfe_locallyStable (hA : 0 < p.A) (hd : 0 < p.d) (hϕ : 0 ≤ p.ϕ) (hβ : 0 ≤ p.β)
    (hr : 0 ≤ p.r) (hR : R0 p < 1) :
    ∃ δ C μ : ℝ, 0 < δ ∧ 0 < C ∧ 0 < μ ∧ ∀ x₀ : Fin 4 → ℝ, ‖x₀ - dfe p‖ < δ →
      (∃ x, x 0 = x₀ ∧ IsSolution p x) ∧
      ∀ x, IsSolution p x → x 0 = x₀ → ∀ t, 0 ≤ t →
        ‖x t - dfe p‖ ≤ C * exp (-(μ * t)) * ‖x₀ - dfe p‖ := by
  have hneg := ngm_sub_neg hA hd hϕ hβ hr hR
  have htot := total_dfe (p := p) hd hϕ
  have hAd : 0 < p.A / p.d := div_pos hA hd
  refine locallyStable_of_isHurwitz (by rw [htot]; exact hAd) (field_dfe hd hϕ)
    (jac_isHurwitz p _ hd ?_ ?_)
  all_goals
    have hinfl : infl p (dfe p) * dfe p 0 = p.β * dfe p 0 / (p.A / p.d) ^ p.q := by
      rw [infl, htot]; ring
    have h1 : dfe p 1 = 0 := rfl
    have hsig : 0 ≤ p.ϕ * sig p (dfe p) := mul_nonneg hϕ (vaccProb_pos _ _).le
    rw [hinfl, h1]
  · linarith
  · simp only [mul_zero, neg_zero, zero_sub, sub_zero]
    nlinarith

-- For `A, d > 0`, `q ∈ [0, 1]` and `ϕ, r ≥ 0`, `E₀` is unstable when `R₀ > 1`: forward solutions
-- starting in `Γ` arbitrarily close to `E₀` leave a fixed neighbourhood of it.
private theorem dfe_unstable (hA : 0 < p.A) (hd : 0 < p.d) (hq0 : 0 ≤ p.q) (hq1 : p.q ≤ 1)
    (hϕ : 0 ≤ p.ϕ) (hr : 0 ≤ p.r) (hR : 1 < R0 p) :
    ∃ ε > 0, ∀ δ > 0, ∃ x, IsSolution p x ∧ x 0 ∈ region p ∧ ‖x 0 - dfe p‖ < δ ∧
      ∃ t, 0 ≤ t ∧ ε ≤ ‖x t - dfe p‖ := by
  have hAd : 0 < p.A / p.d := div_pos hA hd
  set Q := (p.A / p.d) ^ p.q with hQdef
  have hQ : 0 < Q := rpow_pos_of_pos hAd _
  set S₀ := dfe p 0 with hS₀def
  have hS₀ : 0 < S₀ := dfe_zero_pos hA hd hϕ
  have hrd : 0 < p.r + p.d := by linarith
  have hFV : p.r + p.d < p.β * S₀ / Q := by
    rw [R0_eq_div, lt_div_iff₀ (by positivity), one_mul] at hR
    rw [lt_div_iff₀ hQ]
    linarith
  have hβpos : 0 < p.β := by
    by_contra h
    push Not at h
    have : p.β * S₀ / Q ≤ 0 := div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg h hS₀.le) hQ.le
    linarith
  set κ := (p.β * S₀ / Q - (p.r + p.d)) / 2 with hκ
  have hκpos : 0 < κ := by rw [hκ]; linarith
  set ε := min (κ * Q / p.β) S₀ with hε
  have hεpos : 0 < ε := lt_min (by positivity) hS₀
  refine ⟨ε, hεpos, fun δ hδ => ?_⟩
  set η := min (δ / 2) (min (ε / 2) (S₀ / 2)) with hη
  have hηpos : 0 < η := by positivity
  have hηδ : η < δ := (min_le_left _ _).trans_lt (by linarith)
  have hηε : η < ε := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith)
  have hηS : η ≤ S₀ := ((min_le_right _ _).trans (min_le_right _ _)).trans (by linarith)
  set x₀ : Fin 4 → ℝ := ![S₀ - η, η, 0, dfe p 3] with hx₀
  have hdfe3 : 0 ≤ dfe p 3 := (dfe_mem_region hA hd hϕ).1 3
  have hx₀N : total x₀ = p.A / p.d := by
    rw [← total_dfe (p := p) hd hϕ]
    simp [total, hx₀, dfe, hS₀def]
  have hx₀Γ : x₀ ∈ region p := by
    refine ⟨fun i => ?_, hx₀N.le⟩
    fin_cases i <;> simp [hx₀] <;> linarith
  obtain ⟨x, hx0, hxsol, hxΓ⟩ :=
    exists_solution_of_total_eq hA hd hq0 hq1 hr hϕ hx₀Γ hx₀N
  have hdiff : x₀ - dfe p = ![-η, η, 0, 0] := by
    ext i
    fin_cases i <;> simp [hx₀, dfe, hS₀def]
  refine ⟨x, hxsol, hx0 ▸ hx₀Γ, ?_, ?_⟩
  · rw [hx0, hdiff]
    refine (pi_norm_lt_iff hδ).2 fun i => ?_
    fin_cases i <;> simp [abs_of_pos hηpos, hηδ, hδ]
  · by_contra hcon
    push Not at hcon
    -- along `x`, `I' ≥ κ I`, so `I(t) ≥ η e^{κ t}`, which eventually exceeds `ε`
    have hrate : ∀ t, 0 ≤ t → κ * x t 1 ≤ field p (x t) 1 := by
      intro t ht
      have hS : S₀ - ε < x t 0 := by
        have h1 := (norm_le_pi_norm (x t - dfe p) 0).trans_lt (hcon t ht)
        rw [Pi.sub_apply, Real.norm_eq_abs, abs_lt] at h1
        linarith [h1.1]
      have hI0 : 0 ≤ x t 1 := (hxΓ t ht).1.1 1
      rw [field_one_eq, (hxΓ t ht).2]
      have hε' : ε ≤ κ * Q / p.β := min_le_left _ _
      have hcoef : κ ≤ p.β * x t 0 / Q - (p.r + p.d) := by
        have h2 : p.β * ε / Q ≤ κ := by
          rw [div_le_iff₀ hQ]
          calc p.β * ε ≤ p.β * (κ * Q / p.β) := mul_le_mul_of_nonneg_left hε' hβpos.le
            _ = κ * Q := by field_simp
        have h3 : p.β * (S₀ - ε) / Q ≤ p.β * x t 0 / Q := by gcongr
        have h4 : p.β * (S₀ - ε) / Q = p.β * S₀ / Q - p.β * ε / Q := by ring
        rw [hκ] at h2 ⊢
        linarith
      exact mul_le_mul_of_nonneg_right hcoef hI0
    have hgrow : ∀ t, 0 ≤ t → η * exp (κ * t) ≤ x t 1 := by
      intro t ht
      have h := le_exp_mul_of_hasDerivWithinAt_Ici (u := fun s => -x s 1)
        (u' := fun s => -field p (x s) 1) (a := -κ)
        (fun s hs => (hasDerivAt_pi.1 (hxsol s hs) 1).neg.hasDerivWithinAt)
        (fun s hs => by have := hrate s hs; linarith) ht
      have hx01 : x 0 1 = η := by rw [hx0]; rfl
      simp only [hx01] at h
      have : exp (-(-κ) * t) = exp (κ * t) := by ring_nf
      rw [this] at h
      linarith
    set t₁ := ε / (η * κ) with ht₁
    have ht₁pos : 0 ≤ t₁ := by positivity
    have hbig : ε < η * exp (κ * t₁) := by
      have h1 := add_one_le_exp (κ * t₁)
      have h2 : η * (κ * t₁ + 1) = ε + η := by rw [ht₁]; field_simp
      nlinarith
    have hsmall : x t₁ 1 < ε := by
      have h1 := (norm_le_pi_norm (x t₁ - dfe p) 1).trans_lt (hcon t₁ ht₁pos)
      rw [Pi.sub_apply, Real.norm_eq_abs, abs_lt] at h1
      have : dfe p 1 = 0 := rfl
      linarith [h1.2]
    linarith [hgrow t₁ ht₁pos]

/-! ### Theorem 2: the endemic equilibrium -/

-- The infection coefficient `c = β / (A / d)^q` on the face `N = A / d`.
private noncomputable def coef (p : Params) : ℝ := p.β / (p.A / p.d) ^ p.q

-- The function `h(I) = A - (r + d) I - (r + d) (d + ϕ s(c I - α)) / c` of the infected number.
private noncomputable def endemicFun (p : Params) (I : ℝ) : ℝ :=
  p.A - (p.r + p.d) * I - (p.r + p.d) * (p.d + p.ϕ * vaccProb p.k (coef p * I - p.α)) / coef p

-- The state `(S, I, r I / d, ϕ S s(c I - α) / d)` with `S = (r + d) / c`; for `d > 0` and `c > 0`
-- it is an equilibrium when `h(I) = 0` (`field_endemicEq`).
private noncomputable def endemicEq (p : Params) (I : ℝ) : Fin 4 → ℝ :=
  ![(p.r + p.d) / coef p, I, p.r * I / p.d,
    p.ϕ * ((p.r + p.d) / coef p) * vaccProb p.k (coef p * I - p.α) / p.d]

private theorem coef_pos_of_one_lt_R0 (hA : 0 < p.A) (hd : 0 < p.d) (hϕ : 0 ≤ p.ϕ)
    (hr : 0 ≤ p.r) (hR : 1 < R0 p) : 0 < coef p := by
  have hQ : 0 < (p.A / p.d) ^ p.q := rpow_pos_of_pos (div_pos hA hd) _
  have hS := dfe_zero_pos hA hd hϕ
  have hrd : 0 < p.r + p.d := by linarith
  rw [R0_eq_div, lt_div_iff₀ (by positivity), one_mul] at hR
  have hβ : 0 < p.β := by
    by_contra h
    push Not at h
    nlinarith [mul_nonpos_of_nonpos_of_nonneg h hS.le]
  exact div_pos hβ hQ

private theorem continuous_endemicFun (p : Params) : Continuous (endemicFun p) := by
  unfold endemicFun vaccProb
  fun_prop

private theorem strictAnti_endemicFun (hd : 0 < p.d) (hk : 0 ≤ p.k) (hϕ : 0 ≤ p.ϕ)
    (hr : 0 ≤ p.r) (hc : 0 < coef p) : StrictAnti (endemicFun p) := by
  intro I I' h
  have hrd : 0 < p.r + p.d := by linarith
  have hσ : vaccProb p.k (coef p * I - p.α) ≤ vaccProb p.k (coef p * I' - p.α) :=
    vaccProb_mono hk (by nlinarith)
  have h1 : (p.r + p.d) * (p.d + p.ϕ * vaccProb p.k (coef p * I - p.α)) / coef p ≤
      (p.r + p.d) * (p.d + p.ϕ * vaccProb p.k (coef p * I' - p.α)) / coef p := by
    gcongr
  simp only [endemicFun]
  nlinarith

-- For `A, d > 0` and `ϕ, r ≥ 0`, if `R₀ > 1` then `h` has a zero in `(0, A / (r + d))`.
private theorem exists_endemicFun_eq_zero (hA : 0 < p.A) (hd : 0 < p.d) (hϕ : 0 ≤ p.ϕ)
    (hr : 0 ≤ p.r) (hR : 1 < R0 p) :
    ∃ I, 0 < I ∧ I < p.A / (p.r + p.d) ∧ endemicFun p I = 0 := by
  have hc := coef_pos_of_one_lt_R0 hA hd hϕ hr hR
  have hrd : 0 < p.r + p.d := by linarith
  have hD := dfe_denom_pos (p := p) hd hϕ
  have hQ : 0 < (p.A / p.d) ^ p.q := rpow_pos_of_pos (div_pos hA hd) _
  have h0 : 0 < endemicFun p 0 := by
    rw [R0_eq_div, lt_div_iff₀ (by positivity), one_mul] at hR
    simp only [endemicFun, mul_zero, zero_sub, sub_zero]
    simp only [dfe, Matrix.cons_val_zero] at hR
    have hR' : (p.r + p.d) * (p.d + p.ϕ * vaccProb p.k (-p.α)) < coef p * p.A := by
      rw [coef]
      rw [mul_div_assoc', lt_div_iff₀ hD] at hR
      rw [div_mul_eq_mul_div, lt_div_iff₀ hQ]
      nlinarith
    rw [sub_pos, div_lt_iff₀ hc]
    linarith
  have hb : endemicFun p (p.A / (p.r + p.d)) < 0 := by
    have hσ := vaccProb_pos p.k (coef p * (p.A / (p.r + p.d)) - p.α)
    simp only [endemicFun]
    rw [mul_div_cancel₀ _ hrd.ne']
    have : 0 < (p.r + p.d) * (p.d + p.ϕ * vaccProb p.k (coef p * (p.A / (p.r + p.d)) - p.α)) /
        coef p := by positivity
    linarith
  have hab : (0 : ℝ) ≤ p.A / (p.r + p.d) := by positivity
  obtain ⟨I, hI, hIz⟩ := intermediate_value_Icc' hab (continuous_endemicFun p).continuousOn
    ⟨hb.le, h0.le⟩
  refine ⟨I, ?_, ?_, hIz⟩
  · rcases hI.1.eq_or_lt with h | h
    · rw [← h] at hIz; linarith
    · exact h
  · rcases hI.2.eq_or_lt with h | h
    · rw [h] at hIz; linarith
    · exact h

private theorem endemicEq_zero (I : ℝ) : endemicEq p I 0 = (p.r + p.d) / coef p := rfl
private theorem endemicEq_one (I : ℝ) : endemicEq p I 1 = I := rfl
private theorem endemicEq_two (I : ℝ) : endemicEq p I 2 = p.r * I / p.d := rfl
private theorem endemicEq_three (I : ℝ) :
    endemicEq p I 3 = p.ϕ * ((p.r + p.d) / coef p) * vaccProb p.k (coef p * I - p.α) / p.d :=
  rfl

private theorem total_endemicEq (hd : 0 < p.d) (hc : 0 < coef p) {I : ℝ}
    (hI : endemicFun p I = 0) : total (endemicEq p I) = p.A / p.d := by
  simp only [endemicFun] at hI
  rw [total, endemicEq_zero, endemicEq_one, endemicEq_two, endemicEq_three, eq_div_iff hd.ne']
  field_simp at hI ⊢
  linear_combination (-1 : ℝ) * hI

private theorem field_endemicEq (hd : 0 < p.d) (hc : 0 < coef p) {I : ℝ}
    (hI : endemicFun p I = 0) : field p (endemicEq p I) = 0 := by
  have htot := total_endemicEq hd hc hI
  have hβ : p.β ≠ 0 := by
    intro h
    simp [coef, h] at hc
  have hQ : (p.A / p.d) ^ p.q ≠ 0 := by
    intro h
    simp [coef, h] at hc
  have hinc : incidenceAt p (p.A / p.d) (endemicEq p I) = (p.r + p.d) * I := by
    rw [incidenceAt, endemicEq_zero, endemicEq_one, coef]
    field_simp
  have hpay : payoffAt p (p.A / p.d) (endemicEq p I) = coef p * I - p.α := by
    rw [payoffAt, endemicEq_one, coef]
    ring
  have h0 : field p (endemicEq p I) 0 = 0 := by
    rw [field_zero_eq, htot, hinc, hpay, endemicEq_zero]
    simp only [endemicFun] at hI
    field_simp at hI ⊢
    linear_combination hI
  have h1 : field p (endemicEq p I) 1 = 0 := by
    have : field p (endemicEq p I) 1 = incidenceAt p (p.A / p.d) (endemicEq p I) -
        (p.r + p.d) * endemicEq p I 1 := by rw [← htot]; rfl
    rw [this, hinc, endemicEq_one, sub_self]
  have h2 : field p (endemicEq p I) 2 = 0 := by
    rw [field_two_eq, endemicEq_one, endemicEq_two]
    field_simp
    ring
  have h3 : field p (endemicEq p I) 3 = 0 := by
    rw [field_three_eq, htot, hpay, endemicEq_zero, endemicEq_three]
    field_simp
    ring
  ext i
  fin_cases i
  exacts [h0, h1, h2, h3]

-- For `A, d > 0` and `k, ϕ, r ≥ 0`, if `R₀ > 1` there is a unique equilibrium in `Γ` with `I > 0`,
-- and it is locally exponentially stable.
private theorem endemic_main (hA : 0 < p.A) (hd : 0 < p.d) (hk : 0 ≤ p.k) (hϕ : 0 ≤ p.ϕ)
    (hr : 0 ≤ p.r) (hR : 1 < R0 p) :
    ∃ E, E ∈ region p ∧ 0 < E 1 ∧ field p E = 0 ∧
      (∀ y ∈ region p, 0 < y 1 → field p y = 0 → y = E) ∧
      ∃ δ C μ : ℝ, 0 < δ ∧ 0 < C ∧ 0 < μ ∧ ∀ x₀ : Fin 4 → ℝ, ‖x₀ - E‖ < δ →
        (∃ x, x 0 = x₀ ∧ IsSolution p x) ∧
        ∀ x, IsSolution p x → x 0 = x₀ → ∀ t, 0 ≤ t →
          ‖x t - E‖ ≤ C * exp (-(μ * t)) * ‖x₀ - E‖ := by
  have hc := coef_pos_of_one_lt_R0 hA hd hϕ hr hR
  have hrd : 0 < p.r + p.d := by linarith
  have hAd : 0 < p.A / p.d := div_pos hA hd
  have hQ : 0 < (p.A / p.d) ^ p.q := rpow_pos_of_pos hAd _
  obtain ⟨I, hI0, -, hIz⟩ := exists_endemicFun_eq_zero hA hd hϕ hr hR
  set E := endemicEq p I with hE
  have htot := total_endemicEq hd hc hIz
  have hfield := field_endemicEq hd hc hIz
  have hσ := vaccProb_pos p.k (coef p * I - p.α)
  have hE0 : 0 < E 0 := by rw [hE, endemicEq_zero]; positivity
  have hE1 : E 1 = I := rfl
  have hΓ : E ∈ region p := by
    refine ⟨fun i => ?_, htot.le⟩
    fin_cases i
    · exact hE0.le
    · exact hI0.le
    · change 0 ≤ p.r * I / p.d; positivity
    · change 0 ≤ p.ϕ * ((p.r + p.d) / coef p) * vaccProb p.k (coef p * I - p.α) / p.d
      positivity
  refine ⟨E, hΓ, hI0, hfield, ?_, ?_⟩
  · -- uniqueness
    intro y hyΓ hy1 hy
    have hNy := total_eq_of_field_eq_zero hd hy
    have h0 : field p y 0 = 0 := by rw [hy]; rfl
    have h1 : field p y 1 = 0 := by rw [hy]; rfl
    have h2 : field p y 2 = 0 := by rw [hy]; rfl
    have h3 : field p y 3 = 0 := by rw [hy]; rfl
    rw [field_one_eq, hNy] at h1
    have hc1 : coef p * y 0 = p.r + p.d := by
      have := (mul_eq_zero.1 h1).resolve_right hy1.ne'
      rw [coef]
      linarith [show p.β / (p.A / p.d) ^ p.q * y 0 = p.β * y 0 / (p.A / p.d) ^ p.q by ring]
    have hy0 : y 0 = (p.r + p.d) / coef p := by
      field_simp
      linarith
    have hpay : payoffAt p (p.A / p.d) y = coef p * y 1 - p.α := by
      simp only [payoffAt, coef]
      ring
    have hinc : incidenceAt p (p.A / p.d) y = (p.r + p.d) * y 1 := by
      rw [incidenceAt, ← hc1, coef]
      ring
    rw [field_zero_eq, hNy, hinc, hpay] at h0
    have hzero : endemicFun p (y 1) = 0 := by
      simp only [endemicFun]
      rw [hy0] at h0
      field_simp at h0 ⊢
      linear_combination h0
    have hyI : y 1 = I :=
      (strictAnti_endemicFun hd hk hϕ hr hc).injective (hzero.trans hIz.symm)
    rw [field_two_eq] at h2
    rw [field_three_eq, hNy, hpay, hyI] at h3
    ext i
    fin_cases i
    · change y 0 = endemicEq p I 0
      rw [endemicEq_zero]
      exact hy0
    · exact hyI
    · change y 2 = endemicEq p I 2
      rw [endemicEq_two, ← hyI]
      field_simp
      linarith
    · change y 3 = endemicEq p I 3
      rw [endemicEq_three, ← hy0]
      field_simp
      linarith
  · -- local stability
    refine locallyStable_of_isHurwitz (by rw [htot]; exact hAd) hfield
      (jac_isHurwitz p _ hd ?_ ?_)
    all_goals
      have hinfl : infl p E = coef p := by
        rw [infl, htot, coef]
        ring
      have hsig : sig p E = vaccProb p.k (coef p * I - p.α) := by
        rw [sig, htot]
        congr 1
        rw [payoffAt, hE, endemicEq_one, coef]
        ring
      have hcE0 : coef p * E 0 = p.r + p.d := by
        rw [hE, endemicEq_zero]
        field_simp
      rw [hinfl, hcE0, hE1]
    · have : 0 ≤ p.ϕ * sig p E := by rw [hsig]; positivity
      nlinarith [mul_pos hc hI0]
    · have hs' : 0 ≤ sig' p E := by
        rw [sig']
        have := vaccProb_lt_one p.k (payoffAt p (total E) E)
        have := vaccProb_pos p.k (payoffAt p (total E) E)
        unfold sig
        apply mul_nonneg hk
        apply mul_nonneg <;> linarith
      have : 0 ≤ E 0 * (p.ϕ * (sig' p E * coef p)) := by positivity
      simp only [sub_self, mul_zero, zero_sub]
      nlinarith [mul_pos hc hI0]

/-! ### The dependence of `R₀` on `k` and `α` -/

-- `R₀ = β S₀* / ((A / d)^q (r + d))` with `S₀* = A / (d + ϕ s(-α))`.
private theorem R0_eq_sir (p : Params) :
    R0 p = p.β * (p.A / (p.d + p.ϕ * vaccProb p.k (-p.α))) / ((p.A / p.d) ^ p.q * (p.r + p.d)) :=
  R0_eq_div p

-- For `A, d > 0`, `ϕ, β, r ≥ 0` and `α ≥ 0`, `R₀` is a monotone function of the rationality `k`.
theorem monotone_R0_k (hA : 0 < p.A) (hd : 0 < p.d) (hϕ : 0 ≤ p.ϕ) (hβ : 0 ≤ p.β)
    (hr : 0 ≤ p.r) (hα : 0 ≤ p.α) : Monotone fun k' => R0 { p with k := k' } := by
  intro k₁ k₂ hk
  simp only [R0_eq_sir]
  have hQ : 0 < (p.A / p.d) ^ p.q * (p.r + p.d) :=
    mul_pos (rpow_pos_of_pos (div_pos hA hd) _) (by linarith)
  have hσ : vaccProb k₂ (-p.α) ≤ vaccProb k₁ (-p.α) := by
    unfold vaccProb
    exact sigmoid_le (by nlinarith)
  have hD₂ : 0 < p.d + p.ϕ * vaccProb k₂ (-p.α) := by
    have := vaccProb_pos k₂ (-p.α)
    positivity
  have hle : p.d + p.ϕ * vaccProb k₂ (-p.α) ≤ p.d + p.ϕ * vaccProb k₁ (-p.α) := by
    have := mul_le_mul_of_nonneg_left hσ hϕ
    linarith
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hA.le hD₂ hle) hβ) hQ.le

-- For `A, d > 0`, `r ≥ 0` and `α, ϕ, β > 0`, `R₀` is a strictly increasing function of the
-- rationality `k`.
theorem strictMono_R0_k (hA : 0 < p.A) (hd : 0 < p.d) (hr : 0 ≤ p.r) (hα : 0 < p.α)
    (hϕ : 0 < p.ϕ) (hβ : 0 < p.β) : StrictMono fun k' => R0 { p with k := k' } := by
  intro k₁ k₂ hk
  simp only [R0_eq_sir]
  have hQ : 0 < (p.A / p.d) ^ p.q * (p.r + p.d) :=
    mul_pos (rpow_pos_of_pos (div_pos hA hd) _) (by linarith)
  have hσ : vaccProb k₂ (-p.α) < vaccProb k₁ (-p.α) := by
    unfold vaccProb
    exact sigmoid_lt (by nlinarith)
  have hD₂ : 0 < p.d + p.ϕ * vaccProb k₂ (-p.α) := by
    have := vaccProb_pos k₂ (-p.α)
    positivity
  have hlt : p.d + p.ϕ * vaccProb k₂ (-p.α) < p.d + p.ϕ * vaccProb k₁ (-p.α) := by
    have := mul_lt_mul_of_pos_left hσ hϕ
    linarith
  exact div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_left (div_lt_div_of_pos_left hA hD₂ hlt) hβ) hQ

-- For `d ≠ 0` and `α > 0`, `R₀ → β A / ((A / d)^q (r + d) d)` as the rationality `k → ∞`.
theorem tendsto_R0_k_atTop (hd : p.d ≠ 0) (hα : 0 < p.α) :
    Tendsto (fun k' => R0 { p with k := k' }) atTop
      (𝓝 (p.β * p.A / ((p.A / p.d) ^ p.q * (p.r + p.d) * p.d))) := by
  have hσ : Tendsto (fun k' => vaccProb k' (-p.α)) atTop (𝓝 0) :=
    tendsto_vaccProb_of_neg (by linarith)
  have hc : ContinuousAt (fun x : ℝ => p.β * (p.A / (p.d + p.ϕ * x)) /
      ((p.A / p.d) ^ p.q * (p.r + p.d))) 0 := by
    refine ContinuousAt.div_const (continuousAt_const.mul
      (continuousAt_const.div (by fun_prop) ?_)) _
    simpa using hd
  have h := hc.tendsto.comp hσ
  have hval : p.β * (p.A / (p.d + p.ϕ * 0)) / ((p.A / p.d) ^ p.q * (p.r + p.d)) =
      p.β * p.A / ((p.A / p.d) ^ p.q * (p.r + p.d) * p.d) := by
    rw [mul_zero, add_zero, mul_div_assoc', div_div]
    congr 1
    ring
  rw [hval] at h
  refine h.congr fun k' => ?_
  simp only [Function.comp_apply, R0_eq_sir]

-- `R₀` without vaccination (`ϕ = 0`) is `β A / ((A / d)^q (r + d) d)`.
theorem R0_phi_zero (p : Params) :
    R0 { p with ϕ := 0 } = p.β * p.A / ((p.A / p.d) ^ p.q * (p.r + p.d) * p.d) := by
  simp only [R0, zero_mul, add_zero]
  rw [show (p.A / p.d) ^ p.q * (p.r + p.d) * (2 * p.d) =
      2 * ((p.A / p.d) ^ p.q * (p.r + p.d) * p.d) by ring, mul_assoc 2 p.β p.A,
    mul_div_mul_left _ _ two_ne_zero]

-- `R₀` with a costless vaccine (`α = 0`) is `β A / ((A / d)^q (r + d) (d + ϕ / 2))`.
theorem R0_alpha_zero (p : Params) :
    R0 { p with α := 0 } = p.β * p.A / ((p.A / p.d) ^ p.q * (p.r + p.d) * (p.d + p.ϕ / 2)) := by
  simp only [R0, mul_zero, zero_div, tanh_zero, sub_zero, mul_one]
  rw [show (p.A / p.d) ^ p.q * (p.r + p.d) * (2 * p.d + p.ϕ) =
      2 * ((p.A / p.d) ^ p.q * (p.r + p.d) * (p.d + p.ϕ / 2)) by ring, mul_assoc 2 p.β p.A,
    mul_div_mul_left _ _ two_ne_zero]

-- For `A, d > 0`, `r ≥ 0` and `ϕ, β > 0`, `R₀` with `α = 0` exceeds
-- `β A / ((A / d)^q (r + d) (d + ϕ))`.
theorem lt_R0_alpha_zero (hA : 0 < p.A) (hd : 0 < p.d) (hr : 0 ≤ p.r) (hϕ : 0 < p.ϕ)
    (hβ : 0 < p.β) :
    p.β * p.A / ((p.A / p.d) ^ p.q * (p.r + p.d) * (p.d + p.ϕ)) < R0 { p with α := 0 } := by
  rw [R0_alpha_zero]
  have hQ : 0 < (p.A / p.d) ^ p.q * (p.r + p.d) :=
    mul_pos (rpow_pos_of_pos (div_pos hA hd) _) (by linarith)
  exact div_lt_div_of_pos_left (mul_pos hβ hA) (by positivity) (by nlinarith [mul_pos hQ hϕ])

/-! ### The threshold theorems -/

/-- **Threshold theorems for the SIRV model with logit vaccination.** Let `p : Params` have
recruitment `A > 0`, death rate `d > 0`, incidence exponent `q ∈ [0, 1]`, rationality `k ≥ 0`,
decision fraction `ϕ ≥ 0`, transmission coefficient `β ≥ 0` and recovery rate `r ≥ 0` (the cost
`α` is any real number). A state `x = (S, I, R, V)` (`x 0, x 1, x 2, x 3`) has total
`N = S + I + R + V` (`total`) and evolves by `ẋ = field p x`:
`Ṡ = A - β S I / N^q - d S - S φ`, `İ = β S I / N^q - (r + d) I`, `Ṙ = r I - d R` and
`V̇ = S φ - d V`, with `φ = ϕ s(W)`, `W = β I / N^q - α` (`payoffAt p N x`) and the smoothed best
response `s(W) = 1 / (1 + e^{-k W})` (`vaccProb k W`); `N ^ q` is Mathlib's real power and
division by zero gives `0`. Let `Γ = {x ∈ ℝ⁴₊ : N ≤ A / d}` (`region p`). A solution on `[0, T]`
(`IsSolutionOn`) has the two-sided derivative `field p (x t)` at every `t ∈ [0, T]`, and a forward
solution (`IsSolution`) at every `t ≥ 0`; norms on `ℝ⁴` are sup norms. Then:

1. For all real `W_p` and `W_n`, `s(W_p - W_n) = e^{k W_p} / (e^{k W_p} + e^{k W_n})`, and for
   every real `W`, `s(W) = (1 + tanh (k W / 2)) / 2 ∈ (0, 1)`. As `k → ∞`, `s(W) → 1` for `W > 0`
   and `s(W) → 0` for `W < 0`, while `s(0) = 1 / 2` for every `k`; and `k = 0` gives `s ≡ 1 / 2`.
2. Along every solution on `[0, T]`, `N' = A - d N` and `N(t) = A / d + e^{-d t} (N(0) - A / d)`
   for `t ∈ [0, T]`. Solutions on `[0, T]` starting in `ℝ⁴₊` stay in `ℝ⁴₊`, and those starting in
   `Γ` stay in `Γ` (positive invariance). The distance to `Γ` of every forward solution starting
   in `ℝ⁴₊` tends to `0` (global attraction).
3. At every state with `I = 0`, `s(W) = (1 - tanh (k α / 2)) / 2`. The disease-free state
   `E₀ = (S₀*, 0, 0, V₀*)` (`dfe p`), with `S₀* = 2 A / (2 d + ϕ (1 - tanh (k α / 2)))` and
   `V₀* = ϕ A (1 - tanh (k α / 2)) / (d (2 d + ϕ (1 - tanh (k α / 2))))`, is an equilibrium in
   `Γ`; it is the only equilibrium with `I = 0`, and `S₀* + V₀* = A / d`.
4. The next-generation method: the `1 × 1` matrix `F = (β S₀* / (A / d)^q)` (`ngmF p`) is the
   derivative in `I` at `E₀` of the incidence `β S I / N^q`, the matrix `V = (r + d)` (`ngmV p`)
   is that of the transfer rate `(r + d) I`, and the spectral radius of `F V⁻¹`
   (`NextGenerationMatrix.R0`) equals
   `R₀ = 2 β A / ((A / d)^q (r + d) (2 d + ϕ (1 - tanh (k α / 2))))` (`R0 p`).
5. Theorem 1. If `R₀ < 1`, then `E₀` is the only equilibrium in `Γ`, and it is locally
   exponentially (hence asymptotically) stable: there are `δ, C, μ > 0` such that every state
   within `δ` of `E₀` is the initial state of a forward solution, and every forward solution `x`
   with `‖x(0) - E₀‖ < δ` satisfies `‖x(t) - E₀‖ ≤ C e^{-μ t} ‖x(0) - E₀‖` for all `t ≥ 0`. If
   `R₀ > 1`, then `E₀` is unstable: for some `ε > 0`, every neighbourhood of `E₀` contains the
   initial state, in `Γ`, of a forward solution that reaches distance at least `ε` from `E₀`.
6. Theorem 2. If `R₀ > 1`, there is an endemic equilibrium `E₁ ∈ Γ` (an equilibrium with
   `I > 0`); it is the only equilibrium in `Γ` with `I > 0`, and it is locally exponentially
   stable in the sense of item 5.
7. The dependence of `R₀` on `k` and `α`. Write `R₀[k := k']` for `R0` of the parameters `p` with
   `k` replaced by a real number `k'`, and `R₀[α := 0]` and `R₀[ϕ := 0]` likewise. Then
   `R₀ = β S₀* / ((A / d)^q (r + d))` with `S₀* = A / (d + ϕ s(-α))`, the susceptible number of
   the disease-free state, depleted by vaccination at the rate `ϕ s(-α)`. If `α ≥ 0`, the map
   `k' ↦ R₀[k := k']` is monotone, and it is strictly increasing if moreover `α, ϕ, β > 0`. If
   `α > 0`, `R₀[k := k'] → β A / ((A / d)^q (r + d) d)` as `k' → ∞`, and this limit is
   `R₀[ϕ := 0]`, the value without vaccination. Finally,
   `R₀[α := 0] = β A / ((A / d)^q (r + d) (d + ϕ / 2))`, which for `ϕ, β > 0` exceeds
   `β A / ((A / d)^q (r + d) (d + ϕ))`.

Source: F. Xu and R. Cressman, "Disease control through voluntary vaccination decisions based on
the smoothed best response", Computational and Mathematical Methods in Medicine 2014 (2014)
825734. The model is its system (1) with the region (2) and the vaccination rate of Section 2.1.
Item 1 is Eqs. (4)–(6) and the remarks after them (`s ∈ (0, 1)`, the cases `k = 0` and
`k → ∞`, and `s(0) = 1 / 2`). Item 2 is the remark after Eq. (2) (`N' = A - d N`, the formula
for `N(t)`, and `Γ` positively invariant and globally attracting). Item 3 is Eq. (7) with the
value of `s` at `W_p = 0`; that `E₀` is the only equilibrium with `I = 0` is in the proof of
Theorem 1, which notes that every other equilibrium has `I ≠ 0`. Item 4 is Eq. (8) and the
next-generation computation (A.1)–(A.3) of the Appendix, with `ℱ = β S I / N^q`,
`𝒱 = r I + d I`, `𝔽 = 2 β A / ((A / d)^q (2 d + ϕ (1 - tanh (k α / 2))))` and `𝕍 = r + d`.
Items 5 and 6 are its Theorems 1 and 2; the source determines `E₁` by Eqs. (11)–(14), through
the intersection of a decreasing and an increasing function. In item 7, the formula
`R₀ = β S₀* / ((A / d)^q (r + d))` combines Eq. (7) with (A.2)–(A.3); Section 4 states that,
when `k`, `α`, `ϕ` and `β` are positive, `R₀` increases with `k` for fixed `ϕ`, `β` and `α`;
Eq. (23) gives the limit as `k → ∞`, which the source identifies with the reproduction number of
its system (19) without vaccination, and Eq. (24) gives `R₀` at `α = 0`.
Standard; not stated in the cited source: the invariance of `ℝ⁴₊` (the source assumes the
variables nonnegative), the conventions for `N ^ q` and for division by zero,
`S₀* + V₀* = A / d`, the precise meanings given here to global attraction, to local
(exponential) stability with existence of solutions, and to instability, the weak monotonicity
of `R₀` in `k` for `α ≥ 0` and `ϕ, β ≥ 0`, the extension of the monotonicity to every real `k`,
and the inequality of item 7 (after Eq. (24) the source remarks only that
`Aβ / ((r + d) (d + ϕ) (A / d)^q) < 1` does not guarantee that `R₀[α := 0] < 1`). -/
theorem sirv_logit_threshold_dynamics (p : Params) (hA : 0 < p.A) (hd : 0 < p.d)
    (hq₀ : 0 ≤ p.q) (hq₁ : p.q ≤ 1) (hk : 0 ≤ p.k) (hϕ : 0 ≤ p.ϕ) (hβ : 0 ≤ p.β)
    (hr : 0 ≤ p.r) :
    -- 1. the smoothed best response
    (∀ Wp Wn : ℝ,
      vaccProb p.k (Wp - Wn) = exp (p.k * Wp) / (exp (p.k * Wp) + exp (p.k * Wn))) ∧
    (∀ W : ℝ, vaccProb p.k W = (1 + tanh (p.k * W / 2)) / 2 ∧ vaccProb p.k W ∈ Ioo 0 1) ∧
    (∀ W : ℝ, 0 < W → Tendsto (fun k => vaccProb k W) atTop (𝓝 1)) ∧
    (∀ W : ℝ, W < 0 → Tendsto (fun k => vaccProb k W) atTop (𝓝 0)) ∧
    (∀ k : ℝ, vaccProb k 0 = 1 / 2) ∧
    (∀ W : ℝ, vaccProb 0 W = 1 / 2) ∧
    -- 2. the total population and the region `Γ`
    (∀ (T : ℝ) (x : ℝ → Fin 4 → ℝ), IsSolutionOn p T x → ∀ t ∈ Icc 0 T,
      HasDerivAt (fun s => total (x s)) (p.A - p.d * total (x t)) t ∧
      total (x t) = p.A / p.d + exp (-(p.d * t)) * (total (x 0) - p.A / p.d)) ∧
    (∀ (T : ℝ) (x : ℝ → Fin 4 → ℝ), IsSolutionOn p T x → (∀ i, 0 ≤ x 0 i) →
      ∀ t ∈ Icc 0 T, ∀ i, 0 ≤ x t i) ∧
    (∀ (T : ℝ) (x : ℝ → Fin 4 → ℝ), IsSolutionOn p T x → x 0 ∈ region p →
      ∀ t ∈ Icc 0 T, x t ∈ region p) ∧
    (∀ x : ℝ → Fin 4 → ℝ, IsSolution p x → (∀ i, 0 ≤ x 0 i) →
      Tendsto (fun t => Metric.infDist (x t) (region p)) atTop (𝓝 0)) ∧
    -- 3. the disease-free equilibrium
    (∀ y : Fin 4 → ℝ, y 1 = 0 →
      vaccProb p.k (payoffAt p (total y) y) = (1 - tanh (p.k * p.α / 2)) / 2) ∧
    dfe p = ![2 * p.A / (2 * p.d + p.ϕ * (1 - tanh (p.k * p.α / 2))), 0, 0,
      p.ϕ * p.A * (1 - tanh (p.k * p.α / 2)) /
        (p.d * (2 * p.d + p.ϕ * (1 - tanh (p.k * p.α / 2))))] ∧
    field p (dfe p) = 0 ∧ (∀ y : Fin 4 → ℝ, field p y = 0 → y 1 = 0 → y = dfe p) ∧
    dfe p ∈ region p ∧ dfe p 0 + dfe p 3 = p.A / p.d ∧
    -- 4. the next-generation method
    HasDerivAt (fun i => incidenceAt p (total (dfe p + Pi.single 1 i)) (dfe p + Pi.single 1 i))
      (ngmF p 0 0) 0 ∧
    HasDerivAt (fun i => (p.r + p.d) * i) (ngmV p 0 0) 0 ∧
    MathlibExt.Biology.Epidemiology.NextGenerationMatrix.R0 (ngmF p) (ngmV p) = R0 p ∧
    -- 5. Theorem 1
    (R0 p < 1 → (∀ y ∈ region p, field p y = 0 → y = dfe p) ∧
      ∃ δ C μ : ℝ, 0 < δ ∧ 0 < C ∧ 0 < μ ∧ ∀ x₀ : Fin 4 → ℝ, ‖x₀ - dfe p‖ < δ →
        (∃ x, x 0 = x₀ ∧ IsSolution p x) ∧
        ∀ x, IsSolution p x → x 0 = x₀ → ∀ t, 0 ≤ t →
          ‖x t - dfe p‖ ≤ C * exp (-(μ * t)) * ‖x₀ - dfe p‖) ∧
    (1 < R0 p → ∃ ε > 0, ∀ δ > 0, ∃ x, IsSolution p x ∧ x 0 ∈ region p ∧
      ‖x 0 - dfe p‖ < δ ∧ ∃ t, 0 ≤ t ∧ ε ≤ ‖x t - dfe p‖) ∧
    -- 6. Theorem 2
    (1 < R0 p → ∃ E ∈ region p, 0 < E 1 ∧ field p E = 0 ∧
      (∀ y ∈ region p, 0 < y 1 → field p y = 0 → y = E) ∧
      ∃ δ C μ : ℝ, 0 < δ ∧ 0 < C ∧ 0 < μ ∧ ∀ x₀ : Fin 4 → ℝ, ‖x₀ - E‖ < δ →
        (∃ x, x 0 = x₀ ∧ IsSolution p x) ∧
        ∀ x, IsSolution p x → x 0 = x₀ → ∀ t, 0 ≤ t →
          ‖x t - E‖ ≤ C * exp (-(μ * t)) * ‖x₀ - E‖) ∧
    -- 7. the dependence of `R₀` on `k` and `α`
    R0 p = p.β * (p.A / (p.d + p.ϕ * vaccProb p.k (-p.α))) / ((p.A / p.d) ^ p.q * (p.r + p.d)) ∧
    (0 ≤ p.α → Monotone fun k' => R0 { p with k := k' }) ∧
    (0 < p.α → 0 < p.ϕ → 0 < p.β → StrictMono fun k' => R0 { p with k := k' }) ∧
    (0 < p.α → Tendsto (fun k' => R0 { p with k := k' }) atTop
      (𝓝 (p.β * p.A / ((p.A / p.d) ^ p.q * (p.r + p.d) * p.d)))) ∧
    R0 { p with ϕ := 0 } = p.β * p.A / ((p.A / p.d) ^ p.q * (p.r + p.d) * p.d) ∧
    R0 { p with α := 0 } = p.β * p.A / ((p.A / p.d) ^ p.q * (p.r + p.d) * (p.d + p.ϕ / 2)) ∧
    (0 < p.ϕ → 0 < p.β →
      p.β * p.A / ((p.A / p.d) ^ p.q * (p.r + p.d) * (p.d + p.ϕ)) < R0 { p with α := 0 }) := by
  refine ⟨vaccProb_sub p.k, fun W => ⟨vaccProb_eq_tanh p.k W, vaccProb_pos _ _,
    vaccProb_lt_one _ _⟩, fun W hW => tendsto_vaccProb_of_pos hW,
    fun W hW => tendsto_vaccProb_of_neg hW, fun k => by simp [vaccProb], vaccProb_zero,
    fun T x hx t ht => ⟨hx.hasDerivAt_total ht, hx.total_eq hd.ne' ht⟩,
    fun T x hx h0 => hx.nonneg hA hd hq₀ hq₁ hr hϕ h0,
    fun T x hx h0 => hx.mem_region hA hd hq₀ hq₁ hr hϕ h0,
    fun x hx h0 => hx.tendsto_infDist_region hA hd hq₀ hq₁ hr hϕ h0,
    fun y hy => by rw [payoffAt, hy, mul_zero, zero_div, zero_sub, vaccProb_neg_eq],
    dfe_eq hd hϕ, field_dfe hd hϕ, fun y hy hI => eq_dfe_of_infected_eq_zero hd hϕ hy hI,
    dfe_mem_region hA hd hϕ, ?_,
    hasDerivAt_incidence_dfe hd hϕ hA, ?_, ngm_R0_eq hA hd hϕ hβ hr,
    fun hR => ⟨fun y hy hfy => eq_dfe_of_field_eq_zero hA hd hk hϕ hβ hr hR.le hy hfy,
      dfe_locallyStable hA hd hϕ hβ hr hR⟩,
    fun hR => dfe_unstable hA hd hq₀ hq₁ hϕ hr hR,
    fun hR => ?_, R0_eq_sir p, fun hα => monotone_R0_k hA hd hϕ hβ hr hα,
    fun hα hϕ' hβ' => strictMono_R0_k hA hd hr hα hϕ' hβ', fun hα => tendsto_R0_k_atTop hd.ne' hα,
    R0_phi_zero p, R0_alpha_zero p, fun hϕ' hβ' => lt_R0_alpha_zero hA hd hr hϕ' hβ'⟩
  · have h := total_dfe (p := p) hd hϕ
    simpa [total, dfe] using h
  · simpa [ngmV] using (hasDerivAt_id' (0 : ℝ)).const_mul (p.r + p.d)
  · obtain ⟨E, hΓ, hE1, hfE, huniq, hstab⟩ := endemic_main hA hd hk hϕ hr hR
    exact ⟨E, hΓ, hE1, hfE, huniq, hstab⟩

end Domains.Biology.Epidemiology.SIRVLogitVaccination

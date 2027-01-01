/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import MathlibExt.Analysis.ODE.LocalExponentialStability
import MathlibExt.Analysis.ODE.LinearizedStabilityExistence
import MathlibExt.Analysis.ODE.PolyhedralInvariant
import MathlibExt.LinearAlgebra.Matrix.RouthHurwitzFinThree
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Viral-load threshold in the fuzzy SIR model with vaccination and treatment

* `Params`: the parameters of the model: a birth and death rate `μ > 0`, a vaccine effectiveness
  `τ ∈ [0, 1)`, an adherence to health protocols `π ∈ [0, 1)`, a treatment effectiveness
  `θ ∈ [0, 1]`, and transmission, recovery and disease-induced death rates `β`, `γ`, `μC`, which
  are nonnegative functions of the viral load.
* `Params.field`: the vector field of the model at a fixed viral load.
* `Params.diseaseFree`: the disease-free equilibrium.
* `Params.reproductionNumber`: the next-generation reproduction number at a viral load.
* `Params.viralLoad_threshold`: for these parameters and each viral load, the disease-free
  equilibrium and the formula for the reproduction number; local stability of the disease-free
  equilibrium below the threshold `1` and its instability above it; above it, the unique endemic
  equilibrium, its coordinates and its local stability; and, on an interval of viral loads where the
  reproduction number is continuous, strictly increasing and crosses `1`, the unique crossing point
  separating the two regimes.

Conventions: states are vectors `x : Fin 3 → ℝ` with `x 0 = S`, `x 1 = I` and `x 2 = R`, with the
sup norm, and viral loads are nonnegative reals. Local asymptotic stability is stated as local
exponential stability (`MathlibExt.Analysis.ODE.IsLocallyExponentiallyStable`) together with a
forward solution (`MathlibExt.Analysis.ODE.IsForwardSolution`) from every state near the
equilibrium, and instability as the failure of Lyapunov stability
(`MathlibExt.Analysis.ODE.IsLyapunovStable`).
-/

public section

namespace Domains.Biology.Epidemiology.FuzzyViralLoadSIR

open MathlibExt.Analysis.ODE MathlibExt.Biology.Epidemiology Filter Topology
open scoped NNReal

/-- **Parameters of the fuzzy SIR model with vaccination and treatment.** A birth and death rate
$\mu > 0$, a vaccine effectiveness $\tau \in [0, 1)$, an adherence to health protocols
$\pi \in [0, 1)$ and a treatment effectiveness $\theta \in [0, 1]$, together with the transmission
rate $\beta(\Omega) \ge 0$, the recovery rate $\gamma(\Omega) \ge 0$ and the disease-induced death
rate $\mu_C(\Omega) \ge 0$ as functions of the viral load $\Omega \ge 0$ of an infective. These
rates are the fuzzy membership functions of the model; here they may be any nonnegative functions
of the viral load.

Source: as defined on the repository page [Viral-load threshold in the fuzzy SIR model with
vaccination and treatment](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/epidemiology/sir-seir-and-sis-models/viral-load-dependent-fuzzy-sir-model/viral-load-threshold-in-the-fuzzy-sir-model.md),
which credits [Muhammad Abdy, Syafruddin Side, Suwardi Annas, Wahyuddin Nur, Wahidah Sanusi, *An
SIR epidemic model for COVID-19 spread with fuzzy parameter: the case of Indonesia* (Equations
(4)–(9) and (13)–(21), Section "Stability analysis" (Theorems 1 and 2 and the
Corollary))][abdy2021sir] (not read; unverified). -/
structure Params where
  /-- The birth and death rate $\mu$. -/
  μ : ℝ
  /-- The vaccine effectiveness $\tau$. -/
  τ : ℝ
  /-- The adherence to health protocols $\pi$. -/
  π : ℝ
  /-- The treatment effectiveness $\theta$. -/
  θ : ℝ
  /-- The transmission rate $\beta(\Omega)$ as a function of the viral load $\Omega$. -/
  β : ℝ≥0 → ℝ
  /-- The recovery rate $\gamma(\Omega)$ as a function of the viral load $\Omega$. -/
  γ : ℝ≥0 → ℝ
  /-- The disease-induced death rate $\mu_C(\Omega)$ as a function of the viral load $\Omega$. -/
  μC : ℝ≥0 → ℝ
  /-- The birth and death rate is positive. -/
  μ_pos : 0 < μ
  /-- The vaccine effectiveness lies in $[0, 1)$. -/
  τ_mem : τ ∈ Set.Ico (0 : ℝ) 1
  /-- The adherence lies in $[0, 1)$. -/
  π_mem : π ∈ Set.Ico (0 : ℝ) 1
  /-- The treatment effectiveness lies in $[0, 1]$. -/
  θ_mem : θ ∈ Set.Icc (0 : ℝ) 1
  /-- The transmission rate is nonnegative. -/
  β_nonneg : ∀ Ω, 0 ≤ β Ω
  /-- The recovery rate is nonnegative. -/
  γ_nonneg : ∀ Ω, 0 ≤ γ Ω
  /-- The disease-induced death rate is nonnegative. -/
  μC_nonneg : ∀ Ω, 0 ≤ μC Ω

namespace Params

variable (P : Params)

/-- **The fuzzy SIR model at a fixed viral load.** Take a birth and death rate $\mu$, a vaccine
effectiveness $\tau$, an adherence to health protocols $\pi$, a treatment effectiveness $\theta$,
and transmission, recovery and disease-induced death rates $\beta$, $\gamma$ and $\mu_C$ as
functions of the viral load, as in the parameters of the model, and fix a viral load
$\Omega \ge 0$. Put $c = (1 - \tau)(1 - \pi)$. The proportions $S$, $I$ and $R$ of susceptible,
infected and recovered individuals evolve by

$$\begin{aligned}
\dot S &= \mu - c\,\beta(\Omega) S I - (\mu + \tau + \pi) S,\\
\dot I &= c\,\beta(\Omega) S I - \big(\mu + \mu_C(\Omega) + \theta + \gamma(\Omega)\big) I,\\
\dot R &= \big(\theta + \gamma(\Omega)\big) I + (\pi + \tau) S - \mu R.
\end{aligned}$$

The vector field is defined for all real $(S, I, R)$, a state with coordinates in this order.

Source: as defined on the repository page [Viral-load threshold in the fuzzy SIR model with
vaccination and treatment](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/epidemiology/sir-seir-and-sis-models/viral-load-dependent-fuzzy-sir-model/viral-load-threshold-in-the-fuzzy-sir-model.md),
which credits [Muhammad Abdy, Syafruddin Side, Suwardi Annas, Wahyuddin Nur, Wahidah Sanusi, *An
SIR epidemic model for COVID-19 spread with fuzzy parameter: the case of Indonesia* (Equations
(4)–(9) and (13)–(21), Section "Stability analysis" (Theorems 1 and 2 and the
Corollary))][abdy2021sir] (not read; unverified). -/
def field (Ω : ℝ≥0) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![P.μ - (1 - P.τ) * (1 - P.π) * P.β Ω * x 0 * x 1 - (P.π + P.τ + P.μ) * x 0,
    (1 - P.τ) * (1 - P.π) * P.β Ω * x 0 * x 1 - (P.θ + P.μC Ω + P.γ Ω + P.μ) * x 1,
    (P.θ + P.γ Ω) * x 1 + (P.π + P.τ) * x 0 - P.μ * x 2]

/-- **The disease-free equilibrium of the fuzzy SIR model.** For a birth and death rate $\mu > 0$,
a vaccine effectiveness $\tau \ge 0$ and an adherence to health protocols $\pi \ge 0$, the state

$$E_0 = \Big(\frac{\mu}{\pi + \tau + \mu},\ 0,\ \frac{\pi + \tau}{\pi + \tau + \mu}\Big)$$

of susceptible, infected and recovered proportions.

Source: as defined on the repository page [Viral-load threshold in the fuzzy SIR model with
vaccination and treatment](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/epidemiology/sir-seir-and-sis-models/viral-load-dependent-fuzzy-sir-model/viral-load-threshold-in-the-fuzzy-sir-model.md),
which credits [Muhammad Abdy, Syafruddin Side, Suwardi Annas, Wahyuddin Nur, Wahidah Sanusi, *An
SIR epidemic model for COVID-19 spread with fuzzy parameter: the case of Indonesia* (Equations
(4)–(9) and (13)–(21), Section "Stability analysis" (Theorems 1 and 2 and the
Corollary))][abdy2021sir] (not read; unverified). -/
noncomputable def diseaseFree : Fin 3 → ℝ :=
  ![P.μ / (P.π + P.τ + P.μ), 0, (P.π + P.τ) / (P.π + P.τ + P.μ)]

/-- **The next-generation reproduction number of the fuzzy SIR model.** Take the parameters of the
model: a birth and death rate $\mu > 0$, a vaccine effectiveness $\tau$, an adherence $\pi$, a
treatment effectiveness $\theta$, and transmission, recovery and disease-induced death rates
$\beta$, $\gamma$ and $\mu_C$ of the viral load. For a viral load $\Omega \ge 0$ put
$c = (1 - \tau)(1 - \pi)$ and $K(\Omega) = \theta + \mu_C(\Omega) + \gamma(\Omega) + \mu > 0$.
The infected proportion $I$ is the only infected class. At the disease-free equilibrium, where
$S = \mu/(\pi + \tau + \mu)$, its rate of new infections is
$F = c\,\beta(\Omega)\,\mu/(\pi + \tau + \mu)$ and its transition rate is $V = K(\Omega)$.
The reproduction number $\mathfrak{R}_0(\Omega)$ is the spectral radius of the $1 \times 1$
next-generation matrix $F V^{-1}$.

Source: as defined on the repository page [Viral-load threshold in the fuzzy SIR model with
vaccination and treatment](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/epidemiology/sir-seir-and-sis-models/viral-load-dependent-fuzzy-sir-model/viral-load-threshold-in-the-fuzzy-sir-model.md),
which credits [Muhammad Abdy, Syafruddin Side, Suwardi Annas, Wahyuddin Nur, Wahidah Sanusi, *An
SIR epidemic model for COVID-19 spread with fuzzy parameter: the case of Indonesia* (Equations
(4)–(9) and (13)–(21), Section "Stability analysis" (Theorems 1 and 2 and the
Corollary))][abdy2021sir] (not read; unverified). -/
noncomputable def reproductionNumber (Ω : ℝ≥0) : ℝ :=
  NextGenerationMatrix.R0
    (((1 - P.τ) * (1 - P.π) * P.β Ω * (P.μ / (P.π + P.τ + P.μ))) •
      (1 : Matrix (Fin 1) (Fin 1) ℝ))
    ((P.θ + P.μC Ω + P.γ Ω + P.μ) • 1)

theorem field_apply (Ω : ℝ≥0) (x : Fin 3 → ℝ) : P.field Ω x =
    ![P.μ - (1 - P.τ) * (1 - P.π) * P.β Ω * x 0 * x 1 - (P.π + P.τ + P.μ) * x 0,
      (1 - P.τ) * (1 - P.π) * P.β Ω * x 0 * x 1 - (P.θ + P.μC Ω + P.γ Ω + P.μ) * x 1,
      (P.θ + P.γ Ω) * x 1 + (P.π + P.τ) * x 0 - P.μ * x 2] := by
  unfold field
  rfl

theorem diseaseFree_eq :
    P.diseaseFree = ![P.μ / (P.π + P.τ + P.μ), 0, (P.π + P.τ) / (P.π + P.τ + P.μ)] := by
  unfold diseaseFree
  rfl

theorem reproductionNumber_def (Ω : ℝ≥0) : P.reproductionNumber Ω =
    NextGenerationMatrix.R0
      (((1 - P.τ) * (1 - P.π) * P.β Ω * (P.μ / (P.π + P.τ + P.μ))) •
        (1 : Matrix (Fin 1) (Fin 1) ℝ))
      ((P.θ + P.μC Ω + P.γ Ω + P.μ) • 1) := by
  unfold reproductionNumber
  rfl

/-- The endemic equilibrium, with the page's coordinates (meaningful when `β Ω > 0`). -/
private noncomputable def endemic (Ω : ℝ≥0) : Fin 3 → ℝ :=
  ![(P.θ + P.μC Ω + P.γ Ω + P.μ) / ((1 - P.τ) * (1 - P.π) * P.β Ω),
    (P.π + P.τ + P.μ) * (P.reproductionNumber Ω - 1) / ((1 - P.τ) * (1 - P.π) * P.β Ω),
    ((P.θ + P.γ Ω) * ((P.π + P.τ + P.μ) * (P.reproductionNumber Ω - 1) /
        ((1 - P.τ) * (1 - P.π) * P.β Ω)) +
      (P.π + P.τ) * ((P.θ + P.μC Ω + P.γ Ω + P.μ) / ((1 - P.τ) * (1 - P.π) * P.β Ω))) / P.μ]

/-! ### Elementary facts -/

private theorem c_pos : 0 < (1 - P.τ) * (1 - P.π) := by
  have h1 := P.τ_mem.2
  have h2 := P.π_mem.2
  have : 0 < 1 - P.τ := by linarith
  have : 0 < 1 - P.π := by linarith
  positivity

private theorem P0_pos : 0 < P.π + P.τ + P.μ := by
  have := P.τ_mem.1
  have := P.π_mem.1
  have := P.μ_pos
  linarith

private theorem K_pos (Ω : ℝ≥0) : 0 < P.θ + P.μC Ω + P.γ Ω + P.μ := by
  have := P.θ_mem.1
  have := P.μC_nonneg Ω
  have := P.γ_nonneg Ω
  have := P.μ_pos
  linarith

private theorem reproductionNumber_eq (Ω : ℝ≥0) :
    P.reproductionNumber Ω = (1 - P.τ) * (1 - P.π) * P.β Ω * P.μ /
      ((P.π + P.τ + P.μ) * (P.θ + P.μC Ω + P.γ Ω + P.μ)) := by
  have hc := P.c_pos
  have hP0 := P.P0_pos
  have hK := P.K_pos Ω
  have hβ := P.β_nonneg Ω
  have hμ := P.μ_pos
  rw [reproductionNumber, NextGenerationMatrix.R0_smul_one_of_nonneg (by positivity) hK]
  field_simp

/-! ### The linearization -/

/-- The Jacobian matrix of the field. -/
private def jac (Ω : ℝ≥0) (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-((1 - P.τ) * (1 - P.π) * P.β Ω * x 1) - (P.π + P.τ + P.μ),
      -((1 - P.τ) * (1 - P.π) * P.β Ω * x 0), 0;
    (1 - P.τ) * (1 - P.π) * P.β Ω * x 1,
      (1 - P.τ) * (1 - P.π) * P.β Ω * x 0 - (P.θ + P.μC Ω + P.γ Ω + P.μ), 0;
    P.π + P.τ, P.θ + P.γ Ω, -P.μ]

private theorem hasFDerivAt_field (Ω : ℝ≥0) (x : Fin 3 → ℝ) :
    HasFDerivAt (P.field Ω) (LinearMap.toContinuousLinearMap (Matrix.toLin' (P.jac Ω x))) x := by
  have e0 := hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 3) x
  have e1 := hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 3) x
  have e2 := hasFDerivAt_apply (𝕜 := ℝ) (2 : Fin 3) x
  apply hasFDerivAt_pi'.2
  intro i
  fin_cases i
  · have hd := ((hasFDerivAt_const P.μ x).sub
      ((e0.const_mul ((1 - P.τ) * (1 - P.π) * P.β Ω)).mul e1)).sub
      (e0.const_mul (P.π + P.τ + P.μ))
    convert hd using 1
    · funext y
      simp [field]
    · ext v
      simp [jac, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_three]
      ring
  · have hd := ((e0.const_mul ((1 - P.τ) * (1 - P.π) * P.β Ω)).mul e1).sub
      (e1.const_mul (P.θ + P.μC Ω + P.γ Ω + P.μ))
    convert hd using 1
    · funext y
      simp [field]
    · ext v
      simp [jac, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_three]
      ring
  · have hd := ((e1.const_mul (P.θ + P.γ Ω)).add (e0.const_mul (P.π + P.τ))).sub
      (e2.const_mul P.μ)
    convert hd using 1
    · funext y
      simp [field]
    · ext v
      simp [jac, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_three]
      ring

private theorem contDiff_field (Ω : ℝ≥0) : ContDiff ℝ 1 (P.field Ω) := by
  have c0 : ContDiff ℝ 1 (fun y : Fin 3 → ℝ => y 0) := contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 0
  have c1 : ContDiff ℝ 1 (fun y : Fin 3 → ℝ => y 1) := contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 1
  have c2 : ContDiff ℝ 1 (fun y : Fin 3 → ℝ => y 2) := contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 2
  refine contDiff_pi.2 fun i => ?_
  fin_cases i
  · exact (contDiff_const.sub ((contDiff_const.mul c0).mul c1)).sub (contDiff_const.mul c0)
  · exact ((contDiff_const.mul c0).mul c1).sub (contDiff_const.mul c1)
  · exact ((contDiff_const.mul c1).add (contDiff_const.mul c0)).sub (contDiff_const.mul c2)

/-! ### Equilibria -/

private theorem field_zero (Ω : ℝ≥0) (x : Fin 3 → ℝ) : P.field Ω x 0 =
    P.μ - (1 - P.τ) * (1 - P.π) * P.β Ω * x 0 * x 1 - (P.π + P.τ + P.μ) * x 0 := rfl

private theorem field_one (Ω : ℝ≥0) (x : Fin 3 → ℝ) : P.field Ω x 1 =
    (1 - P.τ) * (1 - P.π) * P.β Ω * x 0 * x 1 - (P.θ + P.μC Ω + P.γ Ω + P.μ) * x 1 := rfl

private theorem field_two (Ω : ℝ≥0) (x : Fin 3 → ℝ) : P.field Ω x 2 =
    (P.θ + P.γ Ω) * x 1 + (P.π + P.τ) * x 0 - P.μ * x 2 := rfl

private theorem eq_of_apply {x y : Fin 3 → ℝ} (h0 : x 0 = y 0) (h1 : x 1 = y 1)
    (h2 : x 2 = y 2) : x = y := by
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

private theorem diseaseFree_zero : P.diseaseFree 0 = P.μ / (P.π + P.τ + P.μ) := rfl

private theorem diseaseFree_one : P.diseaseFree 1 = 0 := rfl

private theorem diseaseFree_two : P.diseaseFree 2 = (P.π + P.τ) / (P.π + P.τ + P.μ) := rfl

private theorem field_diseaseFree (Ω : ℝ≥0) : P.field Ω P.diseaseFree = 0 := by
  have hP0 := P.P0_pos
  refine eq_of_apply ?_ ?_ ?_
  · change P.field Ω P.diseaseFree 0 = 0
    rw [field_zero, diseaseFree_zero, diseaseFree_one]
    field_simp
    ring
  · change P.field Ω P.diseaseFree 1 = 0
    rw [field_one, diseaseFree_one]
    ring
  · change P.field Ω P.diseaseFree 2 = 0
    rw [field_two, diseaseFree_zero, diseaseFree_one, diseaseFree_two]
    field_simp
    ring

private theorem eq_diseaseFree {Ω : ℝ≥0} {x : Fin 3 → ℝ} (hx : P.field Ω x = 0) (h1 : x 1 = 0) :
    x = P.diseaseFree := by
  have hP0 := P.P0_pos
  have hμ := P.μ_pos
  have e0 : P.field Ω x 0 = 0 := by rw [hx]; rfl
  have e2 : P.field Ω x 2 = 0 := by rw [hx]; rfl
  rw [field_zero, h1] at e0
  rw [field_two, h1] at e2
  have hx0 : x 0 * (P.π + P.τ + P.μ) = P.μ := by linear_combination -e0
  refine eq_of_apply ?_ (by rw [h1, diseaseFree_one]) ?_
  · rw [diseaseFree_zero, eq_div_iff hP0.ne']
    exact hx0
  · rw [diseaseFree_two, eq_div_iff hP0.ne']
    have h : P.μ * (x 2 * (P.π + P.τ + P.μ) - (P.π + P.τ)) = 0 := by
      linear_combination (-(P.π + P.τ + P.μ)) * e2 + (P.π + P.τ) * hx0
    rcases mul_eq_zero.mp h with h | h
    · exact absurd h hμ.ne'
    · linarith

private theorem endemic_zero (Ω : ℝ≥0) : P.endemic Ω 0 =
    (P.θ + P.μC Ω + P.γ Ω + P.μ) / ((1 - P.τ) * (1 - P.π) * P.β Ω) := rfl

private theorem endemic_one (Ω : ℝ≥0) : P.endemic Ω 1 =
    (P.π + P.τ + P.μ) * (P.reproductionNumber Ω - 1) / ((1 - P.τ) * (1 - P.π) * P.β Ω) := rfl

private theorem endemic_two (Ω : ℝ≥0) : P.endemic Ω 2 =
    ((P.θ + P.γ Ω) * P.endemic Ω 1 + (P.π + P.τ) * P.endemic Ω 0) / P.μ := rfl

private theorem mul_endemic_zero {Ω : ℝ≥0} (hβ : (1 - P.τ) * (1 - P.π) * P.β Ω ≠ 0) :
    (1 - P.τ) * (1 - P.π) * P.β Ω * P.endemic Ω 0 = P.θ + P.μC Ω + P.γ Ω + P.μ := by
  rw [endemic_zero]
  exact mul_div_cancel₀ _ hβ

private theorem endemic_one_mul {Ω : ℝ≥0} (hβ : (1 - P.τ) * (1 - P.π) * P.β Ω ≠ 0) :
    P.endemic Ω 1 * ((P.θ + P.μC Ω + P.γ Ω + P.μ) * ((1 - P.τ) * (1 - P.π) * P.β Ω)) =
      (1 - P.τ) * (1 - P.π) * P.β Ω * P.μ -
        (P.π + P.τ + P.μ) * (P.θ + P.μC Ω + P.γ Ω + P.μ) := by
  have hP0 := P.P0_pos
  have hK := P.K_pos Ω
  rw [endemic_one, P.reproductionNumber_eq Ω]
  set cβ := (1 - P.τ) * (1 - P.π) * P.β Ω
  set K := P.θ + P.μC Ω + P.γ Ω + P.μ
  set P0 := P.π + P.τ + P.μ
  field_simp

private theorem field_endemic {Ω : ℝ≥0} (hβ : (1 - P.τ) * (1 - P.π) * P.β Ω ≠ 0) :
    P.field Ω (P.endemic Ω) = 0 := by
  have hμ := P.μ_pos
  have hS := P.mul_endemic_zero hβ
  have hI := P.endemic_one_mul hβ
  refine eq_of_apply ?_ ?_ ?_
  · change P.field Ω (P.endemic Ω) 0 = 0
    rw [field_zero]
    set cβ := (1 - P.τ) * (1 - P.π) * P.β Ω
    set K := P.θ + P.μC Ω + P.γ Ω + P.μ
    set P0 := P.π + P.τ + P.μ
    have h : cβ * (P.μ - cβ * P.endemic Ω 0 * P.endemic Ω 1 - P0 * P.endemic Ω 0) = 0 := by
      linear_combination (-1 : ℝ) * hI + (-(cβ * P.endemic Ω 1) - P0) * hS
    rcases mul_eq_zero.mp h with h | h
    · exact absurd h hβ
    · exact h
  · change P.field Ω (P.endemic Ω) 1 = 0
    rw [field_one, hS]
    ring
  · change P.field Ω (P.endemic Ω) 2 = 0
    rw [field_two, endemic_two]
    field_simp
    ring

private theorem eq_endemic {Ω : ℝ≥0} {x : Fin 3 → ℝ} (hx : P.field Ω x = 0)
    (h1 : x 1 ≠ 0) : x = P.endemic Ω := by
  have hK := P.K_pos Ω
  have hμ := P.μ_pos
  have e0 : P.field Ω x 0 = 0 := by rw [hx]; rfl
  have e1 : P.field Ω x 1 = 0 := by rw [hx]; rfl
  have e2 : P.field Ω x 2 = 0 := by rw [hx]; rfl
  rw [field_zero] at e0
  rw [field_one] at e1
  rw [field_two] at e2
  -- the `I` equation gives `cβ S = K`
  have hS : (1 - P.τ) * (1 - P.π) * P.β Ω * x 0 = P.θ + P.μC Ω + P.γ Ω + P.μ := by
    have h : ((1 - P.τ) * (1 - P.π) * P.β Ω * x 0 - (P.θ + P.μC Ω + P.γ Ω + P.μ)) * x 1 = 0 := by
      linear_combination e1
    rcases mul_eq_zero.mp h with h | h
    · linarith
    · exact absurd h h1
  have hβ : (1 - P.τ) * (1 - P.π) * P.β Ω ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hS
    linarith
  have hx0 : x 0 = P.endemic Ω 0 := by
    rw [endemic_zero, eq_div_iff hβ, mul_comm]
    exact hS
  have hx1 : x 1 = P.endemic Ω 1 := by
    have hI := P.endemic_one_mul hβ
    have hKcβ : (P.θ + P.μC Ω + P.γ Ω + P.μ) * ((1 - P.τ) * (1 - P.π) * P.β Ω) ≠ 0 :=
      mul_ne_zero hK.ne' hβ
    have h : x 1 * ((P.θ + P.μC Ω + P.γ Ω + P.μ) * ((1 - P.τ) * (1 - P.π) * P.β Ω)) =
        (1 - P.τ) * (1 - P.π) * P.β Ω * P.μ -
          (P.π + P.τ + P.μ) * (P.θ + P.μC Ω + P.γ Ω + P.μ) := by
      linear_combination (-((1 - P.τ) * (1 - P.π) * P.β Ω)) * e0 -
        ((1 - P.τ) * (1 - P.π) * P.β Ω * x 1 + (P.π + P.τ + P.μ)) * hS
    exact mul_right_cancel₀ hKcβ (h.trans hI.symm)
  refine eq_of_apply hx0 hx1 ?_
  rw [endemic_two, ← hx0, ← hx1, eq_div_iff hμ.ne']
  linear_combination -e2

private theorem beta_pos {Ω : ℝ≥0} (h : 1 < P.reproductionNumber Ω) :
    0 < (1 - P.τ) * (1 - P.π) * P.β Ω := by
  have hc := P.c_pos
  rcases (P.β_nonneg Ω).lt_or_eq with hb | hb
  · positivity
  · rw [P.reproductionNumber_eq Ω, ← hb] at h
    simp at h
    linarith

private theorem endemic_pos {Ω : ℝ≥0} (h : 1 < P.reproductionNumber Ω) :
    0 < P.endemic Ω 0 ∧ 0 < P.endemic Ω 1 ∧ 0 ≤ P.endemic Ω 2 := by
  have hP0 := P.P0_pos
  have hK := P.K_pos Ω
  have hμ := P.μ_pos
  have hcβ := P.beta_pos h
  have hθγ : 0 ≤ P.θ + P.γ Ω := add_nonneg P.θ_mem.1 (P.γ_nonneg Ω)
  have hπτ : 0 ≤ P.π + P.τ := add_nonneg P.π_mem.1 P.τ_mem.1
  have h0 : 0 < P.endemic Ω 0 := by rw [endemic_zero]; exact div_pos hK hcβ
  have h1 : 0 < P.endemic Ω 1 := by
    rw [endemic_one]
    exact div_pos (mul_pos hP0 (by linarith)) hcβ
  refine ⟨h0, h1, ?_⟩
  rw [endemic_two]
  exact div_nonneg (add_nonneg (mul_nonneg hθγ h1.le) (mul_nonneg hπτ h0.le)) hμ.le

/-! ### Local stability -/

private theorem stable_of_isHurwitz {Ω : ℝ≥0} {E : Fin 3 → ℝ} (heq : P.field Ω E = 0)
    (hJ : (P.jac Ω E).IsHurwitz) :
    IsLocallyExponentiallyStable (P.field Ω) E ∧
      ∀ᶠ x₀ in 𝓝 E, ∃ x : ℝ → Fin 3 → ℝ, x 0 = x₀ ∧ IsForwardSolution (P.field Ω) x := by
  obtain ⟨δ, C, α, hδ, hC, hα, h⟩ :=
    LinearizedStability.exists_solution_and_decay_of_contDiffAt heq
      (P.hasFDerivAt_field Ω E) hJ (P.contDiff_field Ω).contDiffAt
  refine ⟨⟨δ, C, α, hδ, hC, hα, fun x hx hx0 t ht => (h (x 0) hx0).2 x hx rfl t ht⟩, ?_⟩
  filter_upwards [Metric.ball_mem_nhds E hδ] with x₀ hx₀
  obtain ⟨z, hz0, hz⟩ := (h x₀ (by simpa [dist_eq_norm] using hx₀)).1
  exact ⟨z, hz0, hz⟩

private theorem isHurwitz_form₀ {a b d e f h : ℝ} (ha : 0 < a) (hd : d < 0) (hh : 0 < h) :
    (!![-a, b, 0; 0, d, 0; e, f, -h] : Matrix (Fin 3) (Fin 3) ℝ).IsHurwitz := by
  rw [Matrix.isHurwitz_iff_charpoly_coeff_fin_three]
  obtain ⟨h2, h1, h0⟩ :=
    Matrix.charpoly_coeff_fin_three (!![-a, b, 0; 0, d, 0; e, f, -h] : Matrix (Fin 3) (Fin 3) ℝ)
  rw [h2, h1, h0, Matrix.trace_fin_three, Matrix.det_fin_three]
  simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_fin_one, Matrix.cons_val_one, Matrix.cons_val, neg_add_rev, neg_neg, neg_mul,
    mul_neg, mul_zero, zero_mul, sub_zero, neg_zero, add_zero, Left.neg_pos_iff]
  have hD : 0 < -d := by linarith
  refine ⟨by linarith, by nlinarith [mul_pos (mul_pos ha hh) hD], ?_⟩
  nlinarith [mul_pos (mul_pos ha ha) hD, mul_pos (mul_pos ha ha) hh,
    mul_pos (mul_pos ha hD) hh, mul_pos (mul_pos ha hD) hD, mul_pos (mul_pos hD hD) hh,
    mul_pos (mul_pos ha hh) hh, mul_pos (mul_pos hD hh) hh]

private theorem isHurwitz_form₁ {a p k e f h : ℝ} (ha : 0 < a) (hp : 0 < p) (hk : 0 < k)
    (hh : 0 < h) :
    (!![-a - p, -k, 0; a, 0, 0; e, f, -h] : Matrix (Fin 3) (Fin 3) ℝ).IsHurwitz := by
  rw [Matrix.isHurwitz_iff_charpoly_coeff_fin_three]
  obtain ⟨h2, h1, h0⟩ :=
    Matrix.charpoly_coeff_fin_three (!![-a - p, -k, 0; a, 0, 0; e, f, -h] :
      Matrix (Fin 3) (Fin 3) ℝ)
  rw [h2, h1, h0, Matrix.trace_fin_three, Matrix.det_fin_three]
  simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_fin_one, Matrix.cons_val_one, Matrix.cons_val]
  refine ⟨by linarith, by nlinarith [mul_pos (mul_pos hk ha) hh], ?_⟩
  nlinarith [mul_pos (mul_pos hk ha) ha, mul_pos (mul_pos hk ha) hp, mul_pos (mul_pos ha ha) hh,
    mul_pos (mul_pos ha hp) hh, mul_pos (mul_pos hp hp) hh, mul_pos (mul_pos ha hh) hh,
    mul_pos (mul_pos hp hh) hh, mul_pos (mul_pos hk ha) hh]

private theorem jac_eq (Ω : ℝ≥0) (x : Fin 3 → ℝ) : P.jac Ω x =
    !![-((1 - P.τ) * (1 - P.π) * P.β Ω * x 1) - (P.π + P.τ + P.μ),
      -((1 - P.τ) * (1 - P.π) * P.β Ω * x 0), 0;
      (1 - P.τ) * (1 - P.π) * P.β Ω * x 1,
        (1 - P.τ) * (1 - P.π) * P.β Ω * x 0 - (P.θ + P.μC Ω + P.γ Ω + P.μ), 0;
      P.π + P.τ, P.θ + P.γ Ω, -P.μ] := rfl

private theorem stable_diseaseFree {Ω : ℝ≥0} (h : P.reproductionNumber Ω < 1) :
    IsLocallyExponentiallyStable (P.field Ω) P.diseaseFree ∧
      ∀ᶠ x₀ in 𝓝 P.diseaseFree, ∃ x : ℝ → Fin 3 → ℝ, x 0 = x₀ ∧
        IsForwardSolution (P.field Ω) x := by
  have hP0 := P.P0_pos
  have hK := P.K_pos Ω
  have hμ := P.μ_pos
  have hd : (1 - P.τ) * (1 - P.π) * P.β Ω * P.diseaseFree 0 -
      (P.θ + P.μC Ω + P.γ Ω + P.μ) < 0 := by
    rw [P.reproductionNumber_eq Ω, div_lt_one (by positivity)] at h
    rw [diseaseFree_zero, sub_neg, mul_div_assoc', div_lt_iff₀ hP0]
    linarith
  refine P.stable_of_isHurwitz (P.field_diseaseFree Ω) ?_
  rw [jac_eq, diseaseFree_one]
  simpa using isHurwitz_form₀ (b := -((1 - P.τ) * (1 - P.π) * P.β Ω * P.diseaseFree 0))
    (e := P.π + P.τ) (f := P.θ + P.γ Ω) (by linarith : 0 < P.π + P.τ + P.μ) hd hμ

private theorem stable_endemic {Ω : ℝ≥0} (h : 1 < P.reproductionNumber Ω) :
    IsLocallyExponentiallyStable (P.field Ω) (P.endemic Ω) ∧
      ∀ᶠ x₀ in 𝓝 (P.endemic Ω), ∃ x : ℝ → Fin 3 → ℝ, x 0 = x₀ ∧
        IsForwardSolution (P.field Ω) x := by
  have hP0 := P.P0_pos
  have hK := P.K_pos Ω
  have hμ := P.μ_pos
  have hcβ := P.beta_pos h
  have hI := (P.endemic_pos h).2.1
  have hS := P.mul_endemic_zero hcβ.ne'
  refine P.stable_of_isHurwitz (P.field_endemic hcβ.ne') ?_
  rw [jac_eq, hS, sub_self]
  exact isHurwitz_form₁ (mul_pos hcβ hI) hP0 hK hμ

/-! ### Instability of the disease-free equilibrium -/

private theorem simplex_inward (Ω : ℝ≥0) :
    ∀ x ∈ solidSimplex (Fin 3), (∀ i, x i = 0 → 0 ≤ P.field Ω x i) ∧
      (∑ i, x i = 1 → ∑ i, P.field Ω x i ≤ 0) := by
  intro x hx
  have h0 := hx.1 0
  have h1 := hx.1 1
  have hμ := P.μ_pos
  have hθγ : 0 ≤ P.θ + P.γ Ω := add_nonneg P.θ_mem.1 (P.γ_nonneg Ω)
  have hπτ : 0 ≤ P.π + P.τ := add_nonneg P.π_mem.1 P.τ_mem.1
  have hμC := P.μC_nonneg Ω
  refine ⟨fun i hi => ?_, fun hsum => ?_⟩
  · fin_cases i
    · change 0 ≤ P.field Ω x 0
      change x 0 = 0 at hi
      rw [field_zero, hi]
      linarith
    · change 0 ≤ P.field Ω x 1
      change x 1 = 0 at hi
      rw [field_one, hi]
      linarith
    · change 0 ≤ P.field Ω x 2
      change x 2 = 0 at hi
      rw [field_two, hi, mul_zero, sub_zero]
      exact add_nonneg (mul_nonneg hθγ h1) (mul_nonneg hπτ h0)
  · have hs : ∑ i, P.field Ω x i = P.μ * (1 - ∑ i, x i) - P.μC Ω * x 1 := by
      rw [Fin.sum_univ_three, Fin.sum_univ_three, field_zero, field_one, field_two]
      ring
    rw [hs, hsum, sub_self, mul_zero, zero_sub, neg_nonpos]
    exact mul_nonneg hμC h1

private theorem not_isLyapunovStable_diseaseFree {Ω : ℝ≥0}
    (h : 1 < P.reproductionNumber Ω) : ¬ IsLyapunovStable (P.field Ω) P.diseaseFree := by
  have hP0 := P.P0_pos
  have hK := P.K_pos Ω
  have hμ := P.μ_pos
  have hcβ := P.beta_pos h
  set cβ := (1 - P.τ) * (1 - P.π) * P.β Ω with hcβdef
  set K := P.θ + P.μC Ω + P.γ Ω + P.μ with hKdef
  set S0 := P.μ / (P.π + P.τ + P.μ) with hS0def
  have hS0 : 0 < S0 := by positivity
  have hd : 0 < cβ * S0 - K := by
    rw [P.reproductionNumber_eq Ω, one_lt_div (by positivity)] at h
    rw [hS0def, mul_div_assoc', sub_pos, lt_div_iff₀ hP0]
    linarith
  refine not_isLyapunovStable_of_growth (i := 1) (ρ := (cβ * S0 - K) / (2 * cβ))
    (c := (cβ * S0 - K) / 2) (by positivity) (by positivity) ?_ ?_
  · intro y hy hy1
    have h0 : |y 0 - S0| < (cβ * S0 - K) / (2 * cβ) := by
      have := norm_le_pi_norm (y - P.diseaseFree) 0
      rw [Pi.sub_apply, Real.norm_eq_abs, diseaseFree_zero] at this
      exact this.trans_lt hy
    have h0' : S0 - (cβ * S0 - K) / (2 * cβ) < y 0 := by
      linarith [neg_abs_le (y 0 - S0)]
    have hlow : (cβ * S0 - K) / 2 ≤ cβ * y 0 - K := by
      have h2 : cβ * (S0 - (cβ * S0 - K) / (2 * cβ)) = cβ * S0 - (cβ * S0 - K) / 2 := by
        field_simp
      have := mul_lt_mul_of_pos_left h0' hcβ
      linarith
    have hf : P.field Ω y 1 = (cβ * y 0 - K) * y 1 := by
      rw [field_one]
      ring
    rw [hf]
    exact mul_le_mul_of_nonneg_right hlow hy1.le
  · intro r hr
    set s := min (r / 2) (S0 / 2) with hsdef
    have hs0 : 0 < s := lt_min (by positivity) (by positivity)
    have hsr : s < r := (min_le_left _ _).trans_lt (by linarith)
    have hsS : s ≤ S0 / 2 := min_le_right _ _
    have hR0 : 0 ≤ (P.π + P.τ) / (P.π + P.τ + P.μ) :=
      div_nonneg (add_nonneg P.π_mem.1 P.τ_mem.1) hP0.le
    have hsum : S0 + (P.π + P.τ) / (P.π + P.τ + P.μ) = 1 := by
      rw [hS0def, ← add_div, div_eq_one_iff_eq hP0.ne']
      ring
    have hmem : (![S0 - s, s, (P.π + P.τ) / (P.π + P.τ + P.μ)] : Fin 3 → ℝ) ∈
        solidSimplex (Fin 3) := by
      refine ⟨fun i => ?_, ?_⟩
      · fin_cases i
        · change 0 ≤ S0 - s
          linarith
        · change 0 ≤ s
          exact hs0.le
        · exact hR0
      · rw [Fin.sum_univ_three]
        change S0 - s + s + (P.π + P.τ) / (P.π + P.τ + P.μ) ≤ 1
        linarith
    obtain ⟨x, hx0, hx⟩ := exists_forward_solution_solidSimplex
      (P.contDiff_field Ω).locallyLipschitz (P.simplex_inward Ω) 0 hmem
    refine ⟨x, fun t ht => (hx t ht).2, ?_, ?_⟩
    · rw [hx0, pi_norm_lt_iff hr]
      intro i
      fin_cases i
      · change ‖S0 - s - P.diseaseFree 0‖ < r
        rw [diseaseFree_zero, ← hS0def, sub_sub_cancel_left, norm_neg, Real.norm_eq_abs,
          abs_of_pos hs0]
        exact hsr
      · change ‖s - P.diseaseFree 1‖ < r
        rw [diseaseFree_one, sub_zero, Real.norm_eq_abs, abs_of_pos hs0]
        exact hsr
      · change ‖(P.π + P.τ) / (P.π + P.τ + P.μ) - P.diseaseFree 2‖ < r
        rw [diseaseFree_two, sub_self, norm_zero]
        exact hr
    · rw [hx0]
      exact hs0

/-! ### The viral-load threshold -/

private theorem crossing_iff (Ω : ℝ≥0) :
    (1 - P.τ) * (1 - P.π) * P.β Ω * P.μ = (P.π + P.τ + P.μ) * (P.θ + P.μC Ω + P.γ Ω + P.μ) ↔
      P.reproductionNumber Ω = 1 := by
  rw [P.reproductionNumber_eq Ω, div_eq_one_iff_eq (mul_pos P.P0_pos (P.K_pos Ω)).ne']

private theorem stable_of_endemic {Ω : ℝ≥0} (h : 1 < P.reproductionNumber Ω) {E : Fin 3 → ℝ}
    (hE : P.field Ω E = 0) (hE1 : E 1 ≠ 0) :
    IsLocallyExponentiallyStable (P.field Ω) E ∧
      ∀ᶠ x₀ in 𝓝 E, ∃ x : ℝ → Fin 3 → ℝ, x 0 = x₀ ∧ IsForwardSolution (P.field Ω) x := by
  rw [P.eq_endemic hE hE1]
  exact P.stable_endemic h

private theorem threshold {s : Set ℝ≥0} (hs : s.OrdConnected)
    (hcont : ContinuousOn P.reproductionNumber s) (hmono : StrictMonoOn P.reproductionNumber s)
    (hcross : ∃ a ∈ s, ∃ b ∈ s, P.reproductionNumber a < 1 ∧ 1 < P.reproductionNumber b) :
    ∃ Ωs ∈ s, (1 - P.τ) * (1 - P.π) * P.β Ωs * P.μ =
        (P.π + P.τ + P.μ) * (P.θ + P.μC Ωs + P.γ Ωs + P.μ) ∧
      (∀ Ω ∈ s, (1 - P.τ) * (1 - P.π) * P.β Ω * P.μ =
        (P.π + P.τ + P.μ) * (P.θ + P.μC Ω + P.γ Ω + P.μ) → Ω = Ωs) ∧
      ∀ Ω ∈ s, (Ω < Ωs → IsLocallyExponentiallyStable (P.field Ω) P.diseaseFree ∧
          ∀ᶠ x₀ in 𝓝 P.diseaseFree, ∃ x : ℝ → Fin 3 → ℝ, x 0 = x₀ ∧
            IsForwardSolution (P.field Ω) x) ∧
        (Ωs < Ω → ∀ E : Fin 3 → ℝ, P.field Ω E = 0 → E 1 ≠ 0 →
          IsLocallyExponentiallyStable (P.field Ω) E ∧
            ∀ᶠ x₀ in 𝓝 E, ∃ x : ℝ → Fin 3 → ℝ, x 0 = x₀ ∧ IsForwardSolution (P.field Ω) x) := by
  obtain ⟨a, ha, b, hb, hRa, hRb⟩ := hcross
  have hab : a ≤ b := by
    by_contra hba
    have := hmono hb ha (not_le.mp hba)
    linarith
  have hIcc : Set.Icc a b ⊆ s := hs.out ha hb
  obtain ⟨Ωs, hΩs, hR1⟩ := intermediate_value_Icc hab (hcont.mono hIcc) ⟨hRa.le, hRb.le⟩
  have hΩss : Ωs ∈ s := hIcc hΩs
  refine ⟨Ωs, hΩss, (P.crossing_iff Ωs).2 hR1, fun Ω hΩ hcr => ?_, fun Ω hΩ => ⟨fun hlt => ?_,
    fun hlt E hE hE1 => ?_⟩⟩
  · exact hmono.injOn hΩ hΩss (((P.crossing_iff Ω).1 hcr).trans hR1.symm)
  · refine P.stable_diseaseFree ?_
    have := hmono hΩ hΩss hlt
    rwa [hR1] at this
  · refine P.stable_of_endemic ?_ hE hE1
    have := hmono hΩss hΩ hlt
    rwa [hR1] at this

/-- **Viral-load threshold in the fuzzy SIR model with vaccination and treatment.** Take a birth and
death rate $\mu > 0$, a vaccine effectiveness $\tau \in [0, 1)$, an adherence to health protocols
$\pi \in [0, 1)$, a treatment effectiveness $\theta \in [0, 1]$, and transmission, recovery and
disease-induced death rates $\beta(\Omega)$, $\gamma(\Omega)$ and $\mu_C(\Omega)$, nonnegative
functions of the viral load $\Omega \ge 0$. At each viral load $\Omega$ the proportions $S$, $I$
and $R$ of susceptible, infected and recovered individuals follow the fuzzy SIR model. Put
$c = (1 - \tau)(1 - \pi)$ and $K(\Omega) = \theta + \mu_C(\Omega) + \gamma(\Omega) + \mu$, and
let $\mathfrak{R}_0(\Omega)$ be the next-generation reproduction number. An equilibrium is called
locally asymptotically stable here when it is locally exponentially stable and every state near it
is the initial state of a solution on $[0, \infty)$, and unstable when it is not Lyapunov stable.
Then for each viral load $\Omega$:

1. The disease-free equilibrium is
   $E_0 = (\mu/(\pi + \tau + \mu),\ 0,\ (\pi + \tau)/(\pi + \tau + \mu))$: it is an equilibrium,
   and the only one with $I = 0$. Moreover

   $$\mathfrak{R}_0(\Omega) = \frac{c\,\beta(\Omega)\,\mu}{(\pi + \tau + \mu)\,K(\Omega)}.$$

2. $E_0$ is locally asymptotically stable if $\mathfrak{R}_0(\Omega) < 1$ and unstable if
   $\mathfrak{R}_0(\Omega) > 1$.
3. If $\mathfrak{R}_0(\Omega) > 1$, there is exactly one equilibrium with $I \ne 0$, the endemic
   equilibrium $(S^*, I^*, R^*)$, with

   $$S^* = \frac{K(\Omega)}{c\,\beta(\Omega)}, \qquad
   I^* = \frac{(\pi + \tau + \mu)\,(\mathfrak{R}_0(\Omega) - 1)}{c\,\beta(\Omega)}, \qquad
   R^* = \frac{(\theta + \gamma(\Omega))\,I^* + (\pi + \tau)\,S^*}{\mu},$$

   so that $S^* > 0$, $I^* > 0$ and $R^* \ge 0$, and it is locally asymptotically stable.
4. (Viral-load threshold.) Suppose that, on an interval of viral loads, $\Omega \mapsto
   \mathfrak{R}_0(\Omega)$ is continuous and strictly increasing and crosses $1$, taking a value
   below $1$ and a value above $1$. Then the interval contains exactly one viral load $\Omega^*$
   with $c\,\beta(\Omega^*)\,\mu = (\pi + \tau + \mu)\,K(\Omega^*)$, and on the interval the
   disease-free equilibrium is locally asymptotically stable for $\Omega < \Omega^*$ and the endemic
   equilibrium is locally asymptotically stable for $\Omega > \Omega^*$.

Source: as stated on the repository page [Viral-load threshold in the fuzzy SIR model with
vaccination and treatment](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/epidemiology/sir-seir-and-sis-models/viral-load-dependent-fuzzy-sir-model/viral-load-threshold-in-the-fuzzy-sir-model.md),
which credits [Muhammad Abdy, Syafruddin Side, Suwardi Annas, Wahyuddin Nur, Wahidah Sanusi, *An
SIR epidemic model for COVID-19 spread with fuzzy parameter: the case of Indonesia* (Equations
(4)–(9) and (13)–(21), Section "Stability analysis" (Theorems 1 and 2 and the
Corollary))][abdy2021sir] (not read; unverified). -/
theorem viralLoad_threshold :
    (∀ Ω, P.field Ω P.diseaseFree = 0 ∧
      (∀ x : Fin 3 → ℝ, P.field Ω x = 0 → x 1 = 0 → x = P.diseaseFree) ∧
      P.reproductionNumber Ω = (1 - P.τ) * (1 - P.π) * P.β Ω * P.μ /
        ((P.π + P.τ + P.μ) * (P.θ + P.μC Ω + P.γ Ω + P.μ))) ∧
    (∀ Ω, P.reproductionNumber Ω < 1 →
      IsLocallyExponentiallyStable (P.field Ω) P.diseaseFree ∧
        ∀ᶠ x₀ in 𝓝 P.diseaseFree, ∃ x : ℝ → Fin 3 → ℝ, x 0 = x₀ ∧
          IsForwardSolution (P.field Ω) x) ∧
    (∀ Ω, 1 < P.reproductionNumber Ω → ¬ IsLyapunovStable (P.field Ω) P.diseaseFree) ∧
    (∀ Ω, 1 < P.reproductionNumber Ω →
      (∃! E : Fin 3 → ℝ, P.field Ω E = 0 ∧ E 1 ≠ 0) ∧
      ∀ E : Fin 3 → ℝ, P.field Ω E = 0 → E 1 ≠ 0 →
        E 0 = (P.θ + P.μC Ω + P.γ Ω + P.μ) / ((1 - P.τ) * (1 - P.π) * P.β Ω) ∧
        E 1 = (P.π + P.τ + P.μ) * (P.reproductionNumber Ω - 1) /
          ((1 - P.τ) * (1 - P.π) * P.β Ω) ∧
        E 2 = ((P.θ + P.γ Ω) * E 1 + (P.π + P.τ) * E 0) / P.μ ∧
        0 < E 0 ∧ 0 < E 1 ∧ 0 ≤ E 2 ∧
        IsLocallyExponentiallyStable (P.field Ω) E ∧
        ∀ᶠ x₀ in 𝓝 E, ∃ x : ℝ → Fin 3 → ℝ, x 0 = x₀ ∧ IsForwardSolution (P.field Ω) x) ∧
    ∀ s : Set ℝ≥0, s.OrdConnected → ContinuousOn P.reproductionNumber s →
      StrictMonoOn P.reproductionNumber s →
      (∃ a ∈ s, ∃ b ∈ s, P.reproductionNumber a < 1 ∧ 1 < P.reproductionNumber b) →
      ∃ Ωs ∈ s, (1 - P.τ) * (1 - P.π) * P.β Ωs * P.μ =
          (P.π + P.τ + P.μ) * (P.θ + P.μC Ωs + P.γ Ωs + P.μ) ∧
        (∀ Ω ∈ s, (1 - P.τ) * (1 - P.π) * P.β Ω * P.μ =
          (P.π + P.τ + P.μ) * (P.θ + P.μC Ω + P.γ Ω + P.μ) → Ω = Ωs) ∧
        ∀ Ω ∈ s, (Ω < Ωs → IsLocallyExponentiallyStable (P.field Ω) P.diseaseFree ∧
            ∀ᶠ x₀ in 𝓝 P.diseaseFree, ∃ x : ℝ → Fin 3 → ℝ, x 0 = x₀ ∧
              IsForwardSolution (P.field Ω) x) ∧
          (Ωs < Ω → ∀ E : Fin 3 → ℝ, P.field Ω E = 0 → E 1 ≠ 0 →
            IsLocallyExponentiallyStable (P.field Ω) E ∧
              ∀ᶠ x₀ in 𝓝 E, ∃ x : ℝ → Fin 3 → ℝ, x 0 = x₀ ∧
                IsForwardSolution (P.field Ω) x) := by
  refine ⟨fun Ω => ⟨P.field_diseaseFree Ω, fun x hx h1 => P.eq_diseaseFree hx h1,
    P.reproductionNumber_eq Ω⟩, fun Ω h => P.stable_diseaseFree h,
    fun Ω h => P.not_isLyapunovStable_diseaseFree h, fun Ω h => ⟨?_, fun E hE hE1 => ?_⟩,
    fun s hs hcont hmono hcross => P.threshold hs hcont hmono hcross⟩
  · have hcβ := P.beta_pos h
    exact ⟨P.endemic Ω, ⟨P.field_endemic hcβ.ne', (P.endemic_pos h).2.1.ne'⟩,
      fun E hE => P.eq_endemic hE.1 hE.2⟩
  · have hEq := P.eq_endemic hE hE1
    have hpos := P.endemic_pos h
    subst hEq
    exact ⟨P.endemic_zero Ω, P.endemic_one Ω, P.endemic_two Ω, hpos.1, hpos.2.1, hpos.2.2,
      P.stable_endemic h⟩

end Params

end Domains.Biology.Epidemiology.FuzzyViralLoadSIR

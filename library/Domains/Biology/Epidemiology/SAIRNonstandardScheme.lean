/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.MetricSpace.Pseudo.Constructions
public import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Nonstandard finite-difference scheme for the SAIR model with saturated incidence

For positive parameters $\mu, \beta_0, \alpha, \sigma, \delta, d, \epsilon, r$ (`Params`), the SAIR
model with saturated incidence (`vectorField`) has the basic reproduction number
$R_0 = \beta_0\sigma/((\sigma + \delta + \epsilon + \mu)(r + d + \mu))$, the spectral radius of its
next-generation matrix (`R0_eq`). For a step size $\tau > 0$ and $h = 1 - e^{-\tau}$, the
nonstandard (Mickens-type) explicit scheme (`step`) maps states of nonnegative reals to states of
nonnegative reals. For positive initial data the scheme has a unique solution, all of whose states
are positive, and its fixed points are exactly the equilibria of the model with nonnegative
coordinates (`positivity_and_equilibria`). For $\mu = 1/2$, $\beta_0 = 20$, $\alpha = 1/100$,
$\sigma = 1$, $\delta = \epsilon = r = d = 1/100$ and $\tau = \ln 2$, one step from
$(S, A, I, R) = (1/2, 0, 1/2, 0)$ raises the total population from $1$ to about $1.94$
(`one_step_total`); with the same parameters, a forward Euler step of size $1/5$ from that state
makes $S$ negative (`forwardEuler_negative`). When $R_0 > 1$, the disease-free equilibrium
$(1, 0, 0, 0)$ of the scheme is unstable (`dfe_unstable`).
-/

public section

open NNReal MathlibExt.Biology.Epidemiology

namespace Domains.Biology.Epidemiology.SAIRNonstandardScheme

/-- **Parameters of the SAIR model with saturated incidence.** The model has
eight positive parameters: the common birth and death rate $\mu$, the transmission rate $\beta_0$,
the saturation constant $\alpha$ of the incidence $\beta_0 S I/(1 + \alpha I^2)$, the progression
rate $\sigma$ from asymptomatic to symptomatic infection, the disease mortalities $\delta$ and $d$
of asymptomatic and symptomatic individuals, the recovery rate $\epsilon$ of asymptomatic
individuals, and the treatment or quarantine rate $r$.

Source: as defined on the repository page
[Nonstandard finite-difference scheme for a SAIR model with saturated incidence](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/epidemiology/fractional-spatial-and-discrete-sir-type-models/sair-model-with-saturated-incidence/nonstandard-finite-difference-scheme-for-a-sair-model-with-saturated-incidence.md),
which credits [J. E. Macías-Díaz, A. Raza, N. Ahmed and M. Rafiq, *Analysis of a nonstandard
computer method to simulate a nonlinear stochastic epidemiological model of coronavirus-like
diseases* (Section 1, Eqs. (1.1)–(1.5) and Theorem 1; Section 2.4, Eq. (2.10); Section 3,
Theorems 2–4, Lemma 5 and Theorem 6)][maciasdiaz2021analysis] (not read; unverified). -/
structure Params where
  /-- The birth and death rate $\mu$. -/
  μ : ℝ
  /-- The transmission rate $\beta_0$. -/
  β₀ : ℝ
  /-- The saturation constant $\alpha$. -/
  α : ℝ
  /-- The progression rate $\sigma$ from asymptomatic to symptomatic infection. -/
  σ : ℝ
  /-- The disease mortality $\delta$ of asymptomatic individuals. -/
  δ : ℝ
  /-- The disease mortality $d$ of symptomatic individuals. -/
  d : ℝ
  /-- The recovery rate $\epsilon$ of asymptomatic individuals. -/
  ε : ℝ
  /-- The treatment or quarantine rate $r$. -/
  r : ℝ
  /-- The birth and death rate is positive. -/
  μ_pos : 0 < μ
  /-- The transmission rate is positive. -/
  β₀_pos : 0 < β₀
  /-- The saturation constant is positive. -/
  α_pos : 0 < α
  /-- The progression rate is positive. -/
  σ_pos : 0 < σ
  /-- The asymptomatic disease mortality is positive. -/
  δ_pos : 0 < δ
  /-- The symptomatic disease mortality is positive. -/
  d_pos : 0 < d
  /-- The asymptomatic recovery rate is positive. -/
  ε_pos : 0 < ε
  /-- The treatment or quarantine rate is positive. -/
  r_pos : 0 < r

/-- **SAIR model with saturated incidence.** Let
$\mu, \beta_0, \alpha, \sigma, \delta, d, \epsilon, r > 0$ be the common birth and death rate, the
transmission rate, the saturation constant, the progression rate, the disease mortalities of
asymptomatic and symptomatic individuals, the asymptomatic recovery rate and the treatment or
quarantine rate. For the susceptible, asymptomatic, symptomatic infected and recovered (or
quarantined) fractions $S, A, I, R$ of a population, the model is

$$S' = \mu - \frac{\beta_0 S I}{1 + \alpha I^2} - \mu S, \qquad
A' = \frac{\beta_0 S I}{1 + \alpha I^2} - (\sigma + \delta + \epsilon + \mu)A,$$

$$I' = \sigma A - (r + d + \mu)I, \qquad R' = rI + \epsilon A - \mu R.$$

The populations of the model are the states with $S, A, I, R \ge 0$; the right-hand side is
defined for every real state, since $1 + \alpha I^2 > 0$.

Source: as defined on the repository page
[Nonstandard finite-difference scheme for a SAIR model with saturated incidence](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/epidemiology/fractional-spatial-and-discrete-sir-type-models/sair-model-with-saturated-incidence/nonstandard-finite-difference-scheme-for-a-sair-model-with-saturated-incidence.md),
which credits [J. E. Macías-Díaz, A. Raza, N. Ahmed and M. Rafiq, *Analysis of a nonstandard
computer method to simulate a nonlinear stochastic epidemiological model of coronavirus-like
diseases* (Section 1, Eqs. (1.1)–(1.5) and Theorem 1; Section 2.4, Eq. (2.10); Section 3,
Theorems 2–4, Lemma 5 and Theorem 6)][maciasdiaz2021analysis] (not read; unverified). -/
noncomputable def vectorField (p : Params) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![p.μ - p.β₀ * x 0 * x 2 / (1 + p.α * x 2 ^ 2) - p.μ * x 0,
    p.β₀ * x 0 * x 2 / (1 + p.α * x 2 ^ 2) - (p.σ + p.δ + p.ε + p.μ) * x 1,
    p.σ * x 1 - (p.r + p.d + p.μ) * x 2,
    p.r * x 2 + p.ε * x 1 - p.μ * x 3]

-- The right-hand side of the SAIR model, unfolded.
theorem vectorField_eq (p : Params) (x : Fin 4 → ℝ) :
    vectorField p x =
      ![p.μ - p.β₀ * x 0 * x 2 / (1 + p.α * x 2 ^ 2) - p.μ * x 0,
        p.β₀ * x 0 * x 2 / (1 + p.α * x 2 ^ 2) - (p.σ + p.δ + p.ε + p.μ) * x 1,
        p.σ * x 1 - (p.r + p.d + p.μ) * x 2,
        p.r * x 2 + p.ε * x 1 - p.μ * x 3] := by
  unfold vectorField
  rfl

/-- **Nonstandard finite-difference scheme for the SAIR model.** Let
$\mu, \beta_0, \alpha, \sigma, \delta, d, \epsilon, r > 0$ be the parameters of the SAIR model with
saturated incidence (the common birth and death rate, the transmission rate, the saturation
constant, the progression rate, the disease mortalities of asymptomatic and symptomatic individuals,
the asymptomatic recovery rate and the treatment or quarantine rate), let $\tau > 0$ be a step size,
and let $h = 1 - e^{-\tau}$. The nonstandard (Mickens-type) explicit scheme sends a state
$(S, A, I, R)$ of nonnegative reals to $(S', A', I', R')$ with

$$S' = \frac{S + h\mu}{1 + h\mu + \dfrac{h\beta_0 I}{1 + \alpha I^2}}, \qquad
A' = \frac{A + \dfrac{h\beta_0 S I}{1 + \alpha I^2}}{1 + h(\sigma + \delta + \epsilon + \mu)},$$

$$I' = \frac{I + h\sigma A}{1 + h(r + d + \mu)}, \qquad
R' = \frac{R + h r I + h\epsilon A}{1 + h\mu}.$$

Every denominator is at least $1$, so the new state is again nonnegative. The repository page
corrects the source's printed $A$-denominator $1 + h(\sigma + \delta\epsilon + \mu)$
(not read; unverified) to $1 + h(\sigma + \delta + \epsilon + \mu)$.

Source: as defined on the repository page
[Nonstandard finite-difference scheme for a SAIR model with saturated incidence](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/epidemiology/fractional-spatial-and-discrete-sir-type-models/sair-model-with-saturated-incidence/nonstandard-finite-difference-scheme-for-a-sair-model-with-saturated-incidence.md),
which credits [J. E. Macías-Díaz, A. Raza, N. Ahmed and M. Rafiq, *Analysis of a nonstandard
computer method to simulate a nonlinear stochastic epidemiological model of coronavirus-like
diseases* (Section 1, Eqs. (1.1)–(1.5) and Theorem 1; Section 2.4, Eq. (2.10); Section 3,
Theorems 2–4, Lemma 5 and Theorem 6)][maciasdiaz2021analysis] (not read; unverified). -/
noncomputable def step (p : Params) (τ : Set.Ioi (0 : ℝ)) (x : Fin 4 → ℝ≥0) : Fin 4 → ℝ≥0 :=
  have hh : 0 ≤ 1 - Real.exp (-(τ : ℝ)) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_of_lt τ.2)))
  have := p.μ_pos
  have := p.β₀_pos
  have := p.α_pos
  have := p.σ_pos
  have := p.δ_pos
  have := p.d_pos
  have := p.ε_pos
  have := p.r_pos
  ![⟨((x 0 : ℝ) + (1 - Real.exp (-(τ : ℝ))) * p.μ) /
      (1 + (1 - Real.exp (-(τ : ℝ))) * p.μ +
        (1 - Real.exp (-(τ : ℝ))) * p.β₀ * x 2 / (1 + p.α * (x 2 : ℝ) ^ 2)), by positivity⟩,
    ⟨((x 1 : ℝ) + (1 - Real.exp (-(τ : ℝ))) * p.β₀ * x 0 * x 2 / (1 + p.α * (x 2 : ℝ) ^ 2)) /
      (1 + (1 - Real.exp (-(τ : ℝ))) * (p.σ + p.δ + p.ε + p.μ)), by positivity⟩,
    ⟨((x 2 : ℝ) + (1 - Real.exp (-(τ : ℝ))) * p.σ * x 1) /
      (1 + (1 - Real.exp (-(τ : ℝ))) * (p.r + p.d + p.μ)), by positivity⟩,
    ⟨((x 3 : ℝ) + (1 - Real.exp (-(τ : ℝ))) * p.r * x 2 +
        (1 - Real.exp (-(τ : ℝ))) * p.ε * x 1) / (1 + (1 - Real.exp (-(τ : ℝ))) * p.μ),
      by positivity⟩]

-- One step of the nonstandard scheme, in real coordinates.
theorem coe_step (p : Params) (τ : Set.Ioi (0 : ℝ)) (x : Fin 4 → ℝ≥0) :
    (step p τ x 0 : ℝ) = ((x 0 : ℝ) + (1 - Real.exp (-(τ : ℝ))) * p.μ) /
        (1 + (1 - Real.exp (-(τ : ℝ))) * p.μ +
          (1 - Real.exp (-(τ : ℝ))) * p.β₀ * x 2 / (1 + p.α * (x 2 : ℝ) ^ 2)) ∧
      (step p τ x 1 : ℝ) = ((x 1 : ℝ) + (1 - Real.exp (-(τ : ℝ))) * p.β₀ * x 0 * x 2 /
          (1 + p.α * (x 2 : ℝ) ^ 2)) / (1 + (1 - Real.exp (-(τ : ℝ))) * (p.σ + p.δ + p.ε + p.μ)) ∧
      (step p τ x 2 : ℝ) = ((x 2 : ℝ) + (1 - Real.exp (-(τ : ℝ))) * p.σ * x 1) /
        (1 + (1 - Real.exp (-(τ : ℝ))) * (p.r + p.d + p.μ)) ∧
      (step p τ x 3 : ℝ) = ((x 3 : ℝ) + (1 - Real.exp (-(τ : ℝ))) * p.r * x 2 +
          (1 - Real.exp (-(τ : ℝ))) * p.ε * x 1) / (1 + (1 - Real.exp (-(τ : ℝ))) * p.μ) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rfl

-- One step keeps positive states positive.
private theorem step_pos (p : Params) (τ : Set.Ioi (0 : ℝ)) {x : Fin 4 → ℝ≥0}
    (hx : ∀ i, 0 < x i) (i : Fin 4) : 0 < step p τ x i := by
  have hh : 0 < 1 - Real.exp (-(τ : ℝ)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr τ.2))
  have := p.μ_pos; have := p.β₀_pos; have := p.α_pos; have := p.σ_pos; have := p.δ_pos
  have := p.d_pos; have := p.ε_pos; have := p.r_pos
  have h0 : (0 : ℝ) < x 0 := hx 0
  have h1 : (0 : ℝ) < x 1 := hx 1
  have h2 : (0 : ℝ) < x 2 := hx 2
  have h3 : (0 : ℝ) < x 3 := hx 3
  obtain ⟨e0, e1, e2, e3⟩ := coe_step p τ x
  have g0 : (0 : ℝ) < step p τ x 0 := by rw [e0]; positivity
  have g1 : (0 : ℝ) < step p τ x 1 := by rw [e1]; positivity
  have g2 : (0 : ℝ) < step p τ x 2 := by rw [e2]; positivity
  have g3 : (0 : ℝ) < step p τ x 3 := by rw [e3]; positivity
  fin_cases i
  exacts [g0, g1, g2, g3]

/-- **Basic reproduction number of the SAIR model.** Let
$\mu, \beta_0, \alpha, \sigma, \delta, d, \epsilon, r > 0$ be the parameters of the SAIR model
$S' = \mu - \beta_0 S I/(1 + \alpha I^2) - \mu S$, $A' = \beta_0 S I/(1 + \alpha I^2) - (\sigma +
\delta + \epsilon + \mu)A$, $I' = \sigma A - (r + d + \mu)I$, $R' = rI + \epsilon A - \mu R$. At the
disease-free state $(S, A, I, R) = (1, 0, 0, 0)$, the new-infection term
$\beta_0 S I/(1 + \alpha I^2)$ has derivative $\beta_0$ with respect to $I$, and the losses and
transfers of the infected compartments $(A, I)$ are $(\sigma + \delta + \epsilon + \mu)A$ and
$(r + d + \mu)I - \sigma A$. So the next-generation matrices are

$$F = \begin{pmatrix} 0 & \beta_0 \\ 0 & 0 \end{pmatrix}, \qquad
V = \begin{pmatrix} \sigma + \delta + \epsilon + \mu & 0 \\ -\sigma & r + d + \mu \end{pmatrix},$$

and the basic reproduction number, the spectral radius of $F V^{-1}$, is

$$R_0 = \frac{\beta_0 \sigma}{(\sigma + \delta + \epsilon + \mu)(r + d + \mu)}.$$

Source: as stated on the repository page
[Nonstandard finite-difference scheme for a SAIR model with saturated incidence](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/epidemiology/fractional-spatial-and-discrete-sir-type-models/sair-model-with-saturated-incidence/nonstandard-finite-difference-scheme-for-a-sair-model-with-saturated-incidence.md),
which credits [J. E. Macías-Díaz, A. Raza, N. Ahmed and M. Rafiq, *Analysis of a nonstandard
computer method to simulate a nonlinear stochastic epidemiological model of coronavirus-like
diseases* (Section 1, Eqs. (1.1)–(1.5) and Theorem 1; Section 2.4, Eq. (2.10); Section 3,
Theorems 2–4, Lemma 5 and Theorem 6)][maciasdiaz2021analysis] (not read; unverified). -/
theorem R0_eq (p : Params) :
    HasDerivAt (fun i : ℝ ↦ p.β₀ * 1 * i / (1 + p.α * i ^ 2)) p.β₀ 0 ∧
      NextGenerationMatrix.R0 !![0, p.β₀; 0, 0]
          !![p.σ + p.δ + p.ε + p.μ, 0; -p.σ, p.r + p.d + p.μ] =
        p.β₀ * p.σ / ((p.σ + p.δ + p.ε + p.μ) * (p.r + p.d + p.μ)) := by
  have := p.μ_pos; have := p.β₀_pos; have := p.σ_pos; have := p.δ_pos
  have := p.d_pos; have := p.ε_pos; have := p.r_pos
  refine ⟨?_, ?_⟩
  · have hf : HasDerivAt (fun i : ℝ ↦ p.β₀ * 1 * i) (p.β₀ * 1 * 1) 0 :=
      (hasDerivAt_id (0 : ℝ)).const_mul _
    have hg : HasDerivAt (fun i : ℝ ↦ 1 + p.α * i ^ 2)
        (p.α * (((2 : ℕ) : ℝ) * (0 : ℝ) ^ (2 - 1))) 0 :=
      ((hasDerivAt_pow 2 (0 : ℝ)).const_mul p.α).const_add 1
    convert hf.div hg (by norm_num) using 1
    simp
  · set kA := p.σ + p.δ + p.ε + p.μ with hkA
    set kI := p.r + p.d + p.μ with hkI
    have hA : 0 < kA := by positivity
    have hI : 0 < kI := by positivity
    have hinv : (!![kA, 0; -p.σ, kI] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ =
        !![kA⁻¹, 0; p.σ / (kA * kI), kI⁻¹] := by
      refine Matrix.inv_eq_right_inv ?_
      rw [Matrix.mul_fin_two, Matrix.one_fin_two]
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> field_simp
      ring
    set ρ := p.β₀ * p.σ / (kA * kI) with hρ
    have hρ0 : 0 ≤ ρ := by positivity
    have hK : (!![0, p.β₀; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) * !![kA, 0; -p.σ, kI]⁻¹ =
        !![ρ, p.β₀ / kI; 0, 0] := by
      rw [hinv, Matrix.mul_fin_two]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hρ] <;> field_simp
    have hspec : spectrum ℂ ((!![ρ, p.β₀ / kI; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ).map
        (algebraMap ℝ ℂ)) = {(ρ : ℂ), 0} := by
      ext z
      rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
        Matrix.det_fin_two]
      simp [Matrix.algebraMap_matrix_apply, sub_eq_zero]
    rw [NextGenerationMatrix.R0, hK, spectralRadius, quasispectrum_eq_spectrum_union_zero, hspec,
      Set.union_singleton, Set.insert_eq_of_mem (by simp), iSup_insert, iSup_singleton]
    simp [abs_of_nonneg hρ0]

/-- **Positivity and equilibria of the nonstandard scheme.** Let
$\mu, \beta_0, \alpha, \sigma, \delta, d, \epsilon, r > 0$ be the parameters of the SAIR model with
saturated incidence, let $\tau > 0$ and $h = 1 - e^{-\tau}$, and consider the nonstandard scheme,
which sends a state $(S, A, I, R)$ of nonnegative reals to $\big((S + h\mu)/(1 + h\mu + h\beta_0
I/(1 + \alpha I^2)),\ (A + h\beta_0 S I/(1 + \alpha I^2))/(1 + h(\sigma + \delta + \epsilon +
\mu)),\ (I + h\sigma A)/(1 + h(r + d + \mu)),\ (R + h r I + h\epsilon A)/(1 + h\mu)\big)$. Then:

- for every initial state with $S, A, I, R > 0$, the scheme has exactly one solution (a sequence
  of states that starts at the initial state and moves by one step of the scheme at a time), and
  all states of this solution are positive, for every step size $\tau > 0$;
- a state with $S, A, I, R \ge 0$ is a fixed point of the scheme if and only if it is an
  equilibrium of the SAIR model $S' = \mu - \beta_0 S I/(1 + \alpha I^2) - \mu S$,
  $A' = \beta_0 S I/(1 + \alpha I^2) - (\sigma + \delta + \epsilon + \mu)A$,
  $I' = \sigma A - (r + d + \mu)I$, $R' = rI + \epsilon A - \mu R$.

So the scheme has exactly the same disease-free and endemic equilibria as the model.

Source: as stated on the repository page
[Nonstandard finite-difference scheme for a SAIR model with saturated incidence](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/epidemiology/fractional-spatial-and-discrete-sir-type-models/sair-model-with-saturated-incidence/nonstandard-finite-difference-scheme-for-a-sair-model-with-saturated-incidence.md),
which credits [J. E. Macías-Díaz, A. Raza, N. Ahmed and M. Rafiq, *Analysis of a nonstandard
computer method to simulate a nonlinear stochastic epidemiological model of coronavirus-like
diseases* (Section 1, Eqs. (1.1)–(1.5) and Theorem 1; Section 2.4, Eq. (2.10); Section 3,
Theorems 2–4, Lemma 5 and Theorem 6)][maciasdiaz2021analysis] (not read; unverified). -/
theorem positivity_and_equilibria (p : Params) (τ : Set.Ioi (0 : ℝ)) :
    (∀ x₀ : Fin 4 → ℝ≥0, (∀ i, 0 < x₀ i) →
      (∃! X : ℕ → Fin 4 → ℝ≥0, X 0 = x₀ ∧ ∀ n, X (n + 1) = step p τ (X n)) ∧
        ∀ X : ℕ → Fin 4 → ℝ≥0, X 0 = x₀ → (∀ n, X (n + 1) = step p τ (X n)) →
          ∀ n i, 0 < X n i) ∧
      ∀ x : Fin 4 → ℝ≥0, step p τ x = x ↔ vectorField p (fun i ↦ (x i : ℝ)) = 0 := by
  refine ⟨fun x₀ hx₀ ↦ ⟨⟨fun n ↦ (step p τ)^[n] x₀,
    ⟨rfl, fun n ↦ Function.iterate_succ_apply' _ _ _⟩, ?_⟩, ?_⟩, fun x ↦ ?_⟩
  · rintro Y ⟨hY0, hY⟩
    funext n
    induction n with
    | zero => exact hY0
    | succ n ih => rw [hY n, ih, Function.iterate_succ_apply']
  · intro X hX0 hX n
    induction n with
    | zero => rw [hX0]; exact hx₀
    | succ n ih => rw [hX n]; exact step_pos p τ ih
  · have hh : 0 < 1 - Real.exp (-(τ : ℝ)) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr τ.2))
    have := p.μ_pos; have := p.β₀_pos; have := p.α_pos; have := p.σ_pos; have := p.δ_pos
    have := p.d_pos; have := p.ε_pos; have := p.r_pos
    obtain ⟨e0, e1, e2, e3⟩ := coe_step p τ x
    set h := 1 - Real.exp (-(τ : ℝ)) with hh_def
    have x0 : (0 : ℝ) ≤ x 0 := (x 0).2
    have x1 : (0 : ℝ) ≤ x 1 := (x 1).2
    have x2 : (0 : ℝ) ≤ x 2 := (x 2).2
    have x3 : (0 : ℝ) ≤ x 3 := (x 3).2
    have hq : 0 < 1 + p.α * (x 2 : ℝ) ^ 2 := by positivity
    -- Each coordinate of the scheme is fixed exactly when the matching right-hand side vanishes.
    have c0 : (step p τ x 0 : ℝ) = x 0 ↔
        p.μ - p.β₀ * x 0 * x 2 / (1 + p.α * (x 2 : ℝ) ^ 2) - p.μ * x 0 = 0 := by
      rw [e0, div_eq_iff (by positivity)]
      constructor
      · intro H
        have : h * (p.μ - p.β₀ * x 0 * x 2 / (1 + p.α * (x 2 : ℝ) ^ 2) - p.μ * x 0) = 0 := by
          linear_combination H
        exact (mul_eq_zero.mp this).resolve_left hh.ne'
      · intro H
        linear_combination h * H
    have c1 : (step p τ x 1 : ℝ) = x 1 ↔
        p.β₀ * x 0 * x 2 / (1 + p.α * (x 2 : ℝ) ^ 2) - (p.σ + p.δ + p.ε + p.μ) * x 1 = 0 := by
      rw [e1, div_eq_iff (by positivity)]
      constructor
      · intro H
        have : h * (p.β₀ * x 0 * x 2 / (1 + p.α * (x 2 : ℝ) ^ 2) -
            (p.σ + p.δ + p.ε + p.μ) * x 1) = 0 := by
          linear_combination H
        exact (mul_eq_zero.mp this).resolve_left hh.ne'
      · intro H
        linear_combination h * H
    have c2 : (step p τ x 2 : ℝ) = x 2 ↔ p.σ * x 1 - (p.r + p.d + p.μ) * x 2 = 0 := by
      rw [e2, div_eq_iff (by positivity)]
      constructor
      · intro H
        have : h * (p.σ * x 1 - (p.r + p.d + p.μ) * x 2) = 0 := by linear_combination H
        exact (mul_eq_zero.mp this).resolve_left hh.ne'
      · intro H
        linear_combination h * H
    have c3 : (step p τ x 3 : ℝ) = x 3 ↔ p.r * x 2 + p.ε * x 1 - p.μ * x 3 = 0 := by
      rw [e3, div_eq_iff (by positivity)]
      constructor
      · intro H
        have : h * (p.r * x 2 + p.ε * x 1 - p.μ * x 3) = 0 := by linear_combination H
        exact (mul_eq_zero.mp this).resolve_left hh.ne'
      · intro H
        linear_combination h * H
    rw [vectorField_eq]
    simp only [Matrix.cons_eq_zero_iff, Matrix.zero_empty, and_true]
    rw [← c0, ← c1, ← c2, ← c3]
    constructor
    · intro hfix
      simp [hfix]
    · rintro ⟨g0, g1, g2, g3⟩
      funext i
      fin_cases i
      exacts [NNReal.coe_injective g0, NNReal.coe_injective g1, NNReal.coe_injective g2,
        NNReal.coe_injective g3]

/-- **One step of the scheme can raise the total population above $1$.** Take the
parameters $\mu = 1/2$, $\beta_0 = 20$, $\alpha = 1/100$, $\sigma = 1$ and
$\delta = \epsilon = r = d = 1/100$ of the SAIR model with saturated incidence, the step size
$\tau = \ln 2$ (so $h = 1 - e^{-\tau} = 1/2$), and the initial state
$(S, A, I, R) = (1/2, 0, 1/2, 0)$, whose total $S + A + I + R$ is $1$. One step of the
nonstandard scheme, which sends $(S, A, I, R)$ to
$\big((S + h\mu)/(1 + h\mu + h\beta_0 I/(1 + \alpha I^2)),\
(A + h\beta_0 S I/(1 + \alpha I^2))/(1 + h(\sigma + \delta + \epsilon + \mu)),\
(I + h\sigma A)/(1 + h(r + d + \mu)),\ (R + h r I + h\epsilon A)/(1 + h\mu)\big)$,
gives a state whose total lies strictly between $1.935$ and $1.945$, about $1.94$. So the scheme
does not keep the total at most $1$. The source claims that the total stays at most $1$
(not read; unverified); this counterexample is the repository page's.

Source: as stated on the repository page
[Nonstandard finite-difference scheme for a SAIR model with saturated incidence](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/epidemiology/fractional-spatial-and-discrete-sir-type-models/sair-model-with-saturated-incidence/nonstandard-finite-difference-scheme-for-a-sair-model-with-saturated-incidence.md),
which credits [J. E. Macías-Díaz, A. Raza, N. Ahmed and M. Rafiq, *Analysis of a nonstandard
computer method to simulate a nonlinear stochastic epidemiological model of coronavirus-like
diseases* (Section 1, Eqs. (1.1)–(1.5) and Theorem 1; Section 2.4, Eq. (2.10); Section 3,
Theorems 2–4, Lemma 5 and Theorem 6)][maciasdiaz2021analysis] (not read; unverified). -/
theorem one_step_total :
    let p : Params := ⟨1 / 2, 20, 1 / 100, 1, 1 / 100, 1 / 100, 1 / 100, 1 / 100, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    let τ : Set.Ioi (0 : ℝ) := ⟨Real.log 2, Real.log_pos one_lt_two⟩
    let x₀ : Fin 4 → ℝ≥0 := ![1 / 2, 0, 1 / 2, 0]
    ∑ i, (x₀ i : ℝ) = 1 ∧ 1.935 < ∑ i, (step p τ x₀ i : ℝ) ∧ ∑ i, (step p τ x₀ i : ℝ) < 1.945 := by
  intro p τ x₀
  obtain ⟨e0, e1, e2, e3⟩ := coe_step p τ x₀
  have hτ : 1 - Real.exp (-(τ : ℝ)) = 1 / 2 := by
    change 1 - Real.exp (-Real.log 2) = 1 / 2
    rw [Real.exp_neg, Real.exp_log two_pos]
    norm_num
  rw [hτ] at e0 e1 e2 e3
  simp only [Fin.sum_univ_four, e0, e1, e2, e3]
  simp [x₀, p]
  norm_num

/-- **A forward Euler step of the SAIR model can make $S$ negative.** Take the
parameters $\mu = 1/2$, $\beta_0 = 20$, $\alpha = 1/100$, $\sigma = 1$ and
$\delta = \epsilon = r = d = 1/100$ of the SAIR model
$S' = \mu - \beta_0 S I/(1 + \alpha I^2) - \mu S$,
$A' = \beta_0 S I/(1 + \alpha I^2) - (\sigma + \delta + \epsilon + \mu)A$,
$I' = \sigma A - (r + d + \mu)I$, $R' = rI + \epsilon A - \mu R$, write $f$ for its right-hand
side, and take the state $x = (S, A, I, R) = (1/2, 0, 1/2, 0)$. With the moderate step size
$1/5$, the forward Euler step $x + f(x)/5$ has a negative $S$-coordinate.

Source: Derived here from the repository page
[Nonstandard finite-difference scheme for a SAIR model with saturated incidence](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/epidemiology/fractional-spatial-and-discrete-sir-type-models/sair-model-with-saturated-incidence/nonstandard-finite-difference-scheme-for-a-sair-model-with-saturated-incidence.md),
which credits [J. E. Macías-Díaz, A. Raza, N. Ahmed and M. Rafiq, *Analysis of a nonstandard
computer method to simulate a nonlinear stochastic epidemiological model of coronavirus-like
diseases* (Section 1, Eqs. (1.1)–(1.5) and Theorem 1; Section 2.4, Eq. (2.10); Section 3,
Theorems 2–4, Lemma 5 and Theorem 6)][maciasdiaz2021analysis] (not read; unverified). -/
theorem forwardEuler_negative :
    let p : Params := ⟨1 / 2, 20, 1 / 100, 1, 1 / 100, 1 / 100, 1 / 100, 1 / 100, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    let x : Fin 4 → ℝ := ![1 / 2, 0, 1 / 2, 0]
    (x + (1 / 5 : ℝ) • vectorField p x) 0 < 0 := by
  intro p x
  rw [vectorField_eq]
  simp [x, p]
  norm_num

-- Near the disease-free state (`S` close to `1`, `I` small), one step of the infected
-- coordinates multiplies the functional `A + c I` by some `lam > 1`, when `kA kI < β₀ σ`.
private theorem growth_estimate {h β₀ σ α kA kI : ℝ} (hh : 0 < h) (hβ₀ : 0 < β₀) (hσ : 0 < σ)
    (hα : 0 < α) (hkA : 0 < kA) (hkI : 0 < kI) (hR : kA * kI < β₀ * σ) :
    ∃ lam > 1, ∃ c > 0, ∃ s₀ < 1, ∃ i₀ > 0, ∀ S A I : ℝ, s₀ ≤ S → 0 ≤ A → 0 ≤ I → I ≤ i₀ →
      lam * (A + c * I) ≤ (A + h * β₀ * S * I / (1 + α * I ^ 2)) / (1 + h * kA) +
        c * ((I + h * σ * A) / (1 + h * kI)) := by
  -- A level `q₀ < 1` of `S / (1 + α I²)` that still gives growth.
  obtain ⟨q₀, hq₀_def⟩ : ∃ q₀ : ℝ, q₀ = (β₀ * σ + kA * kI) / (2 * (β₀ * σ)) := ⟨_, rfl⟩
  have hβσ : 0 < β₀ * σ := by positivity
  have hq₀pos : 0 < q₀ := by rw [hq₀_def]; positivity
  have hq₀1 : q₀ < 1 := by
    rw [hq₀_def, div_lt_one (by positivity)]
    linarith
  have hq₀R : kA * kI < β₀ * σ * q₀ := by
    have : β₀ * σ * q₀ = (β₀ * σ + kA * kI) / 2 := by
      rw [hq₀_def]
      field_simp
    rw [this]
    linarith
  obtain ⟨a, ha_def⟩ : ∃ a : ℝ, a = 1 / (1 + h * kA) := ⟨_, rfl⟩
  obtain ⟨b, hb_def⟩ : ∃ b : ℝ, b = 1 / (1 + h * kI) := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha_def]; positivity
  have hb0 : 0 < b := by rw [hb_def]; positivity
  have e1 : 1 - a = h * kA * a := by
    rw [ha_def]
    field_simp
    ring
  have e2 : 1 - b = h * kI * b := by
    rw [hb_def]
    field_simp
    ring
  have ha1 : a < 1 := by nlinarith [mul_pos (mul_pos hh hkA) ha0]
  have hb1 : b < 1 := by nlinarith [mul_pos (mul_pos hh hkI) hb0]
  obtain ⟨P, hP_def⟩ : ∃ P : ℝ, P = h * β₀ * q₀ * a := ⟨_, rfl⟩
  obtain ⟨Q, hQ_def⟩ : ∃ Q : ℝ, Q = h * σ * b := ⟨_, rfl⟩
  have hQ : 0 < Q := by rw [hQ_def]; positivity
  have hT : (1 - a) * (1 - b) < P * Q := by
    have hpos : 0 < h * h * a * b := by positivity
    have key := mul_lt_mul_of_pos_left hq₀R hpos
    calc (1 - a) * (1 - b) = h * h * a * b * (kA * kI) := by rw [e1, e2]; ring
      _ < h * h * a * b * (β₀ * σ * q₀) := key
      _ = P * Q := by rw [hP_def, hQ_def]; ring
  -- The growth factor `lam > 1` and the weight `c > 0`.
  obtain ⟨t, ht_def⟩ : ∃ t : ℝ, t = min 1 ((P * Q - (1 - a) * (1 - b)) / 3) := ⟨_, rfl⟩
  have ht0 : 0 < t := by rw [ht_def]; exact lt_min one_pos (div_pos (sub_pos.mpr hT) three_pos)
  have ht1 : t ≤ 1 := by rw [ht_def]; exact min_le_left _ _
  have ht2 : t ≤ (P * Q - (1 - a) * (1 - b)) / 3 := by rw [ht_def]; exact min_le_right _ _
  obtain ⟨c, hc_def⟩ : ∃ c : ℝ, c = (1 + t - a) / Q := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc_def]; exact div_pos (by linarith) hQ
  have hcQ : a + c * Q = 1 + t := by
    rw [hc_def]
    field_simp
    ring
  have hcb : (1 + t) * c ≤ P + c * b := by
    have hg : (1 + t - a) * (1 + t - b) ≤ P * Q := by nlinarith
    have e : (1 + t) * c - c * b = (1 + t - a) * (1 + t - b) / Q := by
      rw [hc_def]
      field_simp
    have : (1 + t - a) * (1 + t - b) / Q ≤ P := by
      rw [div_le_iff₀ hQ]
      linarith
    linarith
  -- A neighbourhood of the disease-free state where `q₀ (1 + α I²) ≤ S`.
  obtain ⟨s₀, hs₀_def⟩ : ∃ s₀ : ℝ, s₀ = (1 + q₀) / 2 := ⟨_, rfl⟩
  have hs₀q : q₀ < s₀ := by rw [hs₀_def]; linarith
  have hs₀1 : s₀ < 1 := by rw [hs₀_def]; linarith
  obtain ⟨i₀, hi₀_def⟩ : ∃ i₀ : ℝ, i₀ = min 1 ((s₀ - q₀) / (q₀ * α)) := ⟨_, rfl⟩
  have hi₀ : 0 < i₀ := by
    rw [hi₀_def]
    exact lt_min one_pos (div_pos (by linarith) (by positivity))
  refine ⟨1 + t, by linarith, c, hc0, s₀, hs₀1, i₀, hi₀, fun S A I hS hA hI hIi ↦ ?_⟩
  have hI1 : I ≤ 1 := hIi.trans (by rw [hi₀_def]; exact min_le_left _ _)
  have hI2 : I ≤ (s₀ - q₀) / (q₀ * α) := hIi.trans (by rw [hi₀_def]; exact min_le_right _ _)
  rw [le_div_iff₀ (by positivity)] at hI2
  have hsq : I ^ 2 ≤ I := by nlinarith
  have hq : q₀ * (1 + α * I ^ 2) ≤ S := by
    have : q₀ * α * I ^ 2 ≤ q₀ * α * I := mul_le_mul_of_nonneg_left hsq (by positivity)
    nlinarith
  have hden : 0 < 1 + α * I ^ 2 := by positivity
  have hX : h * β₀ * q₀ * I ≤ h * β₀ * S * I / (1 + α * I ^ 2) := by
    rw [le_div_iff₀ hden]
    have hnn : 0 ≤ h * β₀ * I := by positivity
    calc h * β₀ * q₀ * I * (1 + α * I ^ 2) = h * β₀ * I * (q₀ * (1 + α * I ^ 2)) := by ring
      _ ≤ h * β₀ * I * S := mul_le_mul_of_nonneg_left hq hnn
      _ = h * β₀ * S * I := by ring
  have f1 : (A + h * β₀ * S * I / (1 + α * I ^ 2)) / (1 + h * kA) =
      (A + h * β₀ * S * I / (1 + α * I ^ 2)) * a := by
    rw [ha_def, mul_one_div]
  have f2 : (I + h * σ * A) / (1 + h * kI) = (I + h * σ * A) * b := by
    rw [hb_def, mul_one_div]
  rw [f1, f2]
  have e3 : (A + h * β₀ * q₀ * I) * a + c * ((I + h * σ * A) * b) =
      A * (a + c * Q) + I * (P + c * b) := by
    rw [hP_def, hQ_def]
    ring
  rw [hcQ] at e3
  have h1 : (A + h * β₀ * q₀ * I) * a ≤ (A + h * β₀ * S * I / (1 + α * I ^ 2)) * a :=
    mul_le_mul_of_nonneg_right (by linarith) ha0.le
  have h2 := mul_le_mul_of_nonneg_left hcb hI
  calc (1 + t) * (A + c * I) = A * (1 + t) + I * ((1 + t) * c) := by ring
    _ ≤ A * (1 + t) + I * (P + c * b) := by linarith
    _ = (A + h * β₀ * q₀ * I) * a + c * ((I + h * σ * A) * b) := e3.symm
    _ ≤ _ := by linarith

/-- **The disease-free equilibrium of the scheme is unstable when $R_0 > 1$.** Let
$\mu, \beta_0, \alpha, \sigma, \delta, d, \epsilon, r > 0$ be the parameters of the SAIR model with
saturated incidence, let $\tau > 0$ and $h = 1 - e^{-\tau}$, and consider the nonstandard scheme,
which sends a state $(S, A, I, R)$ of nonnegative reals to $\big((S + h\mu)/(1 + h\mu + h\beta_0
I/(1 + \alpha I^2)),\ (A + h\beta_0 S I/(1 + \alpha I^2))/(1 + h(\sigma + \delta + \epsilon +
\mu)),\ (I + h\sigma A)/(1 + h(r + d + \mu)),\ (R + h r I + h\epsilon A)/(1 + h\mu)\big)$. Suppose
that

$$R_0 = \frac{\beta_0 \sigma}{(\sigma + \delta + \epsilon + \mu)(r + d + \mu)} > 1.$$

Then the disease-free state $(1, 0, 0, 0)$ is a fixed point of the scheme, and it is unstable:
there is $\eta > 0$ such that, for every $\rho > 0$, some initial state with $S, A, I, R > 0$ at
distance less than $\rho$ from $(1, 0, 0, 0)$ has an iterate at distance at least $\eta$ from
$(1, 0, 0, 0)$. Here the distance between two states is the largest of the distances between
their corresponding coordinates. The source claims that the equilibria of the scheme are stable
(not read; unverified); this instability statement is the repository page's.

Source: as stated on the repository page
[Nonstandard finite-difference scheme for a SAIR model with saturated incidence](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/epidemiology/fractional-spatial-and-discrete-sir-type-models/sair-model-with-saturated-incidence/nonstandard-finite-difference-scheme-for-a-sair-model-with-saturated-incidence.md),
which credits [J. E. Macías-Díaz, A. Raza, N. Ahmed and M. Rafiq, *Analysis of a nonstandard
computer method to simulate a nonlinear stochastic epidemiological model of coronavirus-like
diseases* (Section 1, Eqs. (1.1)–(1.5) and Theorem 1; Section 2.4, Eq. (2.10); Section 3,
Theorems 2–4, Lemma 5 and Theorem 6)][maciasdiaz2021analysis] (not read; unverified). -/
theorem dfe_unstable (p : Params) (τ : Set.Ioi (0 : ℝ))
    (hR : 1 < p.β₀ * p.σ / ((p.σ + p.δ + p.ε + p.μ) * (p.r + p.d + p.μ))) :
    step p τ ![1, 0, 0, 0] = ![1, 0, 0, 0] ∧
      ∃ η > 0, ∀ ρ > 0, ∃ x₀ : Fin 4 → ℝ≥0, (∀ i, 0 < x₀ i) ∧ dist x₀ ![1, 0, 0, 0] < ρ ∧
        ∃ n, η ≤ dist ((step p τ)^[n] x₀) ![1, 0, 0, 0] := by
  have := p.μ_pos; have := p.β₀_pos; have := p.α_pos; have := p.σ_pos; have := p.δ_pos
  have := p.d_pos; have := p.ε_pos; have := p.r_pos
  refine ⟨((positivity_and_equilibria p τ).2 _).mpr ?_, ?_⟩
  · rw [vectorField_eq]
    simp
  have hh : 0 < 1 - Real.exp (-(τ : ℝ)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr τ.2))
  have hkA : 0 < p.σ + p.δ + p.ε + p.μ := by positivity
  have hkI : 0 < p.r + p.d + p.μ := by positivity
  have hβσ : (p.σ + p.δ + p.ε + p.μ) * (p.r + p.d + p.μ) < p.β₀ * p.σ := by
    have := (one_lt_div (by positivity)).mp hR
    linarith
  obtain ⟨lam, hlam, c, hc0, s₀, hs₀1, i₀, hi₀, hgrow⟩ :=
    growth_estimate hh p.β₀_pos p.σ_pos p.α_pos hkA hkI hβσ
  obtain ⟨η, hη_def⟩ : ∃ η : ℝ, η = min (1 - s₀) i₀ := ⟨_, rfl⟩
  have hη : 0 < η := by rw [hη_def]; exact lt_min (by linarith) hi₀
  have hη1 : η ≤ 1 - s₀ := by rw [hη_def]; exact min_le_left _ _
  have hη2 : η ≤ i₀ := by rw [hη_def]; exact min_le_right _ _
  refine ⟨η, hη, fun ρ hρ ↦ ?_⟩
  obtain ⟨e, he_def⟩ : ∃ e : ℝ, e = min (ρ / 2) (η / 2) := ⟨_, rfl⟩
  have he : 0 < e := by rw [he_def]; exact lt_min (by linarith) (by linarith)
  have heρ : e < ρ := by rw [he_def]; exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  refine ⟨![1, ⟨e, he.le⟩, ⟨e, he.le⟩, ⟨e, he.le⟩], ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact one_pos
    all_goals exact (show (0 : ℝ) < e from he)
  · rw [dist_pi_lt_iff hρ]
    intro i
    fin_cases i
    · simp [hρ]
    all_goals
      rw [NNReal.dist_eq]
      change |e - 0| < ρ
      rwa [sub_zero, abs_of_pos he]
  by_contra hcon
  push Not at hcon
  obtain ⟨X, hX_def⟩ : ∃ X : ℕ → Fin 4 → ℝ≥0,
      X = fun n ↦ (step p τ)^[n] ![1, ⟨e, he.le⟩, ⟨e, he.le⟩, ⟨e, he.le⟩] := ⟨_, rfl⟩
  have hXs : ∀ n, X (n + 1) = step p τ (X n) := by
    intro n
    rw [hX_def]
    exact Function.iterate_succ_apply' _ _ _
  -- Every iterate stays in the neighbourhood of the disease-free state.
  have hbound : ∀ n, s₀ ≤ (X n 0 : ℝ) ∧ (X n 1 : ℝ) < η ∧ (X n 2 : ℝ) < η := by
    intro n
    have hd : dist (X n) ![1, 0, 0, 0] < η := by rw [hX_def]; exact hcon n
    have d0 := (dist_le_pi_dist (X n) ![1, 0, 0, 0] 0).trans_lt hd
    have d1 := (dist_le_pi_dist (X n) ![1, 0, 0, 0] 1).trans_lt hd
    have d2 := (dist_le_pi_dist (X n) ![1, 0, 0, 0] 2).trans_lt hd
    simp only [NNReal.dist_eq, Fin.isValue, Matrix.cons_val_zero, NNReal.coe_one,
      Matrix.cons_val_one, NNReal.coe_zero, sub_zero, NNReal.abs_eq, Matrix.cons_val] at d0 d1 d2
    refine ⟨?_, ?_, ?_⟩
    · have := (abs_lt.mp d0).1
      linarith
    · exact d1
    · exact d2
  -- The functional `A + c I` grows geometrically along the orbit.
  have hL : ∀ n, lam ^ n * ((X 0 1 : ℝ) + c * X 0 2) ≤ (X n 1 : ℝ) + c * X n 2 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨b0, b1, b2⟩ := hbound n
      obtain ⟨-, f1, f2, -⟩ := coe_step p τ (X n)
      have hgr := hgrow (X n 0) (X n 1) (X n 2) b0 (X n 1).2 (X n 2).2 (by linarith)
      rw [hXs n, f1, f2]
      calc lam ^ (n + 1) * ((X 0 1 : ℝ) + c * X 0 2)
          = lam * (lam ^ n * ((X 0 1 : ℝ) + c * X 0 2)) := by ring
        _ ≤ lam * ((X n 1 : ℝ) + c * X n 2) := by gcongr
        _ ≤ _ := hgr
  have hL0 : (X 0 1 : ℝ) + c * X 0 2 = e + c * e := by
    rw [hX_def]
    rfl
  rw [hL0] at hL
  have hL0pos : 0 < e + c * e := by positivity
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((η + c * η) / (e + c * e)) hlam
  have h1 := hL n
  obtain ⟨-, b1, b2⟩ := hbound n
  have h2 : (X n 1 : ℝ) + c * X n 2 < η + c * η := by
    have := mul_lt_mul_of_pos_left b2 hc0
    linarith
  rw [div_lt_iff₀ hL0pos] at hn
  linarith

end Domains.Biology.Epidemiology.SAIRNonstandardScheme

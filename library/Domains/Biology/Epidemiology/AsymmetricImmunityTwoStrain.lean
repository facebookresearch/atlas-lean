/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two strains with asymmetric temporary immunity

A population of constant size $N$ is split into susceptibles $S$, individuals infected with
strain $j$ ($I_j$) and individuals temporarily immune after strain $j$ ($R_j$), $j = 1, 2$.
Recovery from strain 1 gives no protection against strain 2; recovery from strain 2 protects
against strain 1 with degree $\epsilon \in [0, 1]$.

* `Params.field`: the model; `Params.IsCoexistence`: a steady state of the model, with
  nonnegative compartments summing to $N$, at which both strains are present.
* `Params.reproduction₁`, `Params.reproduction₂`, `Params.invasion₂₁`, `Params.invasion₁₂`: the
  reproduction numbers $\mathscr R_j = \beta_j/\gamma_j$ and the invasion numbers.
* `Params.coexistence_iff`: for a positive population size, positive transmission, recovery and
  immunity-waning rates and $\epsilon \in [0, 1]$, a coexistence steady state exists if and only
  if all four numbers exceed $1$, and then it is unique.
* `Params.invasion_monotone`: for positive $\beta_1, \beta_2, \gamma_1, \gamma_2, \sigma_2$, if
  $\mathscr R_1 > 1$ then $\mathscr R_{21}$ strictly decreases in $\sigma_1 \ge 0$, from the limit
  $\mathscr R_2$ as $\sigma_1 \to 0^+$ to the limit $\mathscr R_2/\mathscr R_1$ as
  $\sigma_1 \to \infty$, and if $\mathscr R_2 > 1$ then $\mathscr R_{12}$ strictly decreases in
  $\epsilon \in [0, 1]$, to $\mathscr R_1/\mathscr R_2$ at $\epsilon = 1$.

The proof of `Params.coexistence_iff` reduces the steady-state equations to one strictly
increasing equation in $R_2$.
-/

public section

open Filter Topology Set

namespace Domains.Biology.Epidemiology.AsymmetricImmunityTwoStrain

/-- **Parameters of the two-strain model with asymmetric temporary immunity.** A population of
constant size $N$, strains $j = 1, 2$ with transmission rates $\beta_j$, recovery rates
$\gamma_j$ and immunity-waning rates $\sigma_j$ (mean immunity period $\sigma_j^{-1}$), and the
degree $\epsilon$ of protection against strain 1 that recovery from strain 2 gives.

Source: as defined on the repository page [Invasion reproduction numbers for two strains with
asymmetric temporary
immunity](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/multi-strain-models/two-strain-competition-with-asymmetric-temporary-immunity/invasion-reproduction-numbers-for-two-strains-with-asymmetric-temporary-immunity.md),
which credits [M. D. Johnston, B. Pell and D. A. Rubel, *A two-strain model of infectious
disease spread with asymmetric temporary immunity periods and partial cross-immunity* (model
(Eqs (8)–(9)), reproduction numbers (Eq. (10)))][johnstonPellRubel2023twostrain]
(not read; unverified). -/
structure Params where
  /-- The population size. -/
  N : ℝ
  /-- The transmission rate of strain 1. -/
  β₁ : ℝ
  /-- The transmission rate of strain 2. -/
  β₂ : ℝ
  /-- The recovery rate of strain 1. -/
  γ₁ : ℝ
  /-- The recovery rate of strain 2. -/
  γ₂ : ℝ
  /-- The immunity-waning rate after strain 1. -/
  σ₁ : ℝ
  /-- The immunity-waning rate after strain 2. -/
  σ₂ : ℝ
  /-- The degree of protection against strain 1 after recovery from strain 2. -/
  ε : ℝ

/-- **State of the two-strain model.** Susceptibles $S$, the infected $I_1, I_2$ and the
temporarily immune $R_1, R_2$ after strains 1 and 2.

Source: as defined on the repository page [Invasion reproduction numbers for two strains with
asymmetric temporary
immunity](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/multi-strain-models/two-strain-competition-with-asymmetric-temporary-immunity/invasion-reproduction-numbers-for-two-strains-with-asymmetric-temporary-immunity.md),
which credits [M. D. Johnston, B. Pell and D. A. Rubel, *A two-strain model of infectious
disease spread with asymmetric temporary immunity periods and partial cross-immunity* (model
(Eqs (8)–(9)))][johnstonPellRubel2023twostrain] (not read; unverified). -/
@[ext]
structure State where
  /-- The susceptibles. -/
  S : ℝ
  /-- The individuals infected with strain 1. -/
  I₁ : ℝ
  /-- The individuals infected with strain 2. -/
  I₂ : ℝ
  /-- The individuals temporarily immune after strain 1. -/
  R₁ : ℝ
  /-- The individuals temporarily immune after strain 2. -/
  R₂ : ℝ

namespace Params

variable (P : Params)

/-- **The two-strain model with asymmetric temporary immunity.** For a population of size $N$,
transmission rates $\beta_j$, recovery rates $\gamma_j$, immunity-waning rates $\sigma_j$ and
cross-protection $\epsilon$, the rates of change of $(S, I_1, I_2, R_1, R_2)$ are

$$\begin{aligned}
\dot S&=-\tfrac{S}{N}(\beta_1I_1+\beta_2I_2)+\sigma_1R_1+\sigma_2R_2,\\
\dot I_1&=\tfrac{\beta_1}{N}I_1\big(S+(1-\epsilon)R_2\big)-\gamma_1I_1,\qquad
\dot I_2=\tfrac{\beta_2}{N}I_2(S+R_1)-\gamma_2I_2,\\
\dot R_1&=\gamma_1I_1-\sigma_1R_1-\tfrac{\beta_2}{N}R_1I_2,\qquad
\dot R_2=\gamma_2I_2-\sigma_2R_2-\tfrac{\beta_1}{N}(1-\epsilon)R_2I_1 .
\end{aligned}$$

Reading a quotient with zero denominator as $0$ is introduced here.

Source: as defined on the repository page [Invasion reproduction numbers for two strains with
asymmetric temporary
immunity](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/multi-strain-models/two-strain-competition-with-asymmetric-temporary-immunity/invasion-reproduction-numbers-for-two-strains-with-asymmetric-temporary-immunity.md),
which credits [M. D. Johnston, B. Pell and D. A. Rubel, *A two-strain model of infectious
disease spread with asymmetric temporary immunity periods and partial cross-immunity* (model
(Eqs (8)–(9)))][johnstonPellRubel2023twostrain] (not read; unverified). -/
noncomputable def field (x : State) : State where
  S := -(x.S / P.N) * (P.β₁ * x.I₁ + P.β₂ * x.I₂) + P.σ₁ * x.R₁ + P.σ₂ * x.R₂
  I₁ := P.β₁ / P.N * x.I₁ * (x.S + (1 - P.ε) * x.R₂) - P.γ₁ * x.I₁
  I₂ := P.β₂ / P.N * x.I₂ * (x.S + x.R₁) - P.γ₂ * x.I₂
  R₁ := P.γ₁ * x.I₁ - P.σ₁ * x.R₁ - P.β₂ / P.N * x.R₁ * x.I₂
  R₂ := P.γ₂ * x.I₂ - P.σ₂ * x.R₂ - P.β₁ / P.N * (1 - P.ε) * x.R₂ * x.I₁

/-- **Coexistence steady state.** A state of the two-strain model whose compartments are
nonnegative and sum to the population size $N$, at which all five rates of change vanish and
both infected compartments $I_1$ and $I_2$ are positive.

Source: as defined on the repository page [Invasion reproduction numbers for two strains with
asymmetric temporary
immunity](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/multi-strain-models/two-strain-competition-with-asymmetric-temporary-immunity/invasion-reproduction-numbers-for-two-strains-with-asymmetric-temporary-immunity.md),
which credits [M. D. Johnston, B. Pell and D. A. Rubel, *A two-strain model of infectious
disease spread with asymmetric temporary immunity periods and partial cross-immunity*
(Theorems 1-3)][johnstonPellRubel2023twostrain] (not read; unverified). -/
def IsCoexistence (x : State) : Prop :=
  0 ≤ x.S ∧ 0 < x.I₁ ∧ 0 < x.I₂ ∧ 0 ≤ x.R₁ ∧ 0 ≤ x.R₂ ∧
    x.S + x.I₁ + x.I₂ + x.R₁ + x.R₂ = P.N ∧ P.field x = ⟨0, 0, 0, 0, 0⟩

/-- **Reproduction number of strain 1.** $\mathscr R_1 = \beta_1/\gamma_1$, for transmission rate
$\beta_1$ and recovery rate $\gamma_1$. Reading a quotient with zero denominator as $0$ is
introduced here.

Source: as defined on the repository page [Invasion reproduction numbers for two strains with
asymmetric temporary
immunity](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/multi-strain-models/two-strain-competition-with-asymmetric-temporary-immunity/invasion-reproduction-numbers-for-two-strains-with-asymmetric-temporary-immunity.md),
which credits [M. D. Johnston, B. Pell and D. A. Rubel, *A two-strain model of infectious
disease spread with asymmetric temporary immunity periods and partial cross-immunity*
(Eq. (10))][johnstonPellRubel2023twostrain] (not read; unverified). -/
noncomputable def reproduction₁ : ℝ := P.β₁ / P.γ₁

/-- **Reproduction number of strain 2.** $\mathscr R_2 = \beta_2/\gamma_2$, for transmission rate
$\beta_2$ and recovery rate $\gamma_2$. Reading a quotient with zero denominator as $0$ is
introduced here.

Source: as defined on the repository page [Invasion reproduction numbers for two strains with
asymmetric temporary
immunity](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/multi-strain-models/two-strain-competition-with-asymmetric-temporary-immunity/invasion-reproduction-numbers-for-two-strains-with-asymmetric-temporary-immunity.md),
which credits [M. D. Johnston, B. Pell and D. A. Rubel, *A two-strain model of infectious
disease spread with asymmetric temporary immunity periods and partial cross-immunity*
(Eq. (10))][johnstonPellRubel2023twostrain] (not read; unverified). -/
noncomputable def reproduction₂ : ℝ := P.β₂ / P.γ₂

/-- **Invasion number of strain 2.** For reproduction numbers $\mathscr R_1, \mathscr R_2$,
transmission rate $\beta_1$, recovery rate $\gamma_1$ and immunity-waning rate $\sigma_1$ of
strain 1,

$$\mathscr R_{21} = \frac{\mathscr R_2}{\mathscr R_1}\cdot\frac{\beta_1 + \sigma_1}{\gamma_1 +
\sigma_1}.$$

Reading a quotient with zero denominator as $0$ is introduced here.

Source: as defined on the repository page [Invasion reproduction numbers for two strains with
asymmetric temporary
immunity](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/multi-strain-models/two-strain-competition-with-asymmetric-temporary-immunity/invasion-reproduction-numbers-for-two-strains-with-asymmetric-temporary-immunity.md),
which credits [M. D. Johnston, B. Pell and D. A. Rubel, *A two-strain model of infectious
disease spread with asymmetric temporary immunity periods and partial cross-immunity*
(Eq. (10))][johnstonPellRubel2023twostrain] (not read; unverified). -/
noncomputable def invasion₂₁ : ℝ :=
  P.reproduction₂ / P.reproduction₁ * ((P.β₁ + P.σ₁) / (P.γ₁ + P.σ₁))

/-- **Invasion number of strain 1.** For reproduction numbers $\mathscr R_1, \mathscr R_2$,
transmission rate $\beta_2$, recovery rate $\gamma_2$ and immunity-waning rate $\sigma_2$ of
strain 2 and cross-protection $\epsilon$,

$$\mathscr R_{12} = \frac{\mathscr R_1}{\mathscr R_2}\cdot\frac{(1-\epsilon)\beta_2 +
\epsilon\gamma_2 + \sigma_2}{\gamma_2 + \sigma_2}.$$

Reading a quotient with zero denominator as $0$ is introduced here.

Source: as defined on the repository page [Invasion reproduction numbers for two strains with
asymmetric temporary
immunity](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/multi-strain-models/two-strain-competition-with-asymmetric-temporary-immunity/invasion-reproduction-numbers-for-two-strains-with-asymmetric-temporary-immunity.md),
which credits [M. D. Johnston, B. Pell and D. A. Rubel, *A two-strain model of infectious
disease spread with asymmetric temporary immunity periods and partial cross-immunity*
(Eq. (10))][johnstonPellRubel2023twostrain] (not read; unverified). -/
noncomputable def invasion₁₂ : ℝ :=
  P.reproduction₁ / P.reproduction₂ *
    (((1 - P.ε) * P.β₂ + P.ε * P.γ₂ + P.σ₂) / (P.γ₂ + P.σ₂))

-- Unfolds the unexposed definitions, for computations in the tests.
theorem reproduction₁_eq : P.reproduction₁ = P.β₁ / P.γ₁ := by rw [reproduction₁]

-- Unfolds the unexposed definitions, for computations in the tests.
theorem reproduction₂_eq : P.reproduction₂ = P.β₂ / P.γ₂ := by rw [reproduction₂]

-- Unfolds the unexposed definitions, for computations in the tests.
theorem invasion₂₁_eq :
    P.invasion₂₁ = P.reproduction₂ / P.reproduction₁ * ((P.β₁ + P.σ₁) / (P.γ₁ + P.σ₁)) := by
  rw [invasion₂₁]

-- Unfolds the unexposed definitions, for computations in the tests.
theorem invasion₁₂_eq : P.invasion₁₂ = P.reproduction₁ / P.reproduction₂ *
    (((1 - P.ε) * P.β₂ + P.ε * P.γ₂ + P.σ₂) / (P.γ₂ + P.σ₂)) := by
  rw [invasion₁₂]

/-! ### Reduction of the coexistence equations to one equation in `R₂` -/

/-- The susceptibles at which strain 1 is at equilibrium with no cross-protection. -/
private noncomputable def u : ℝ := P.N * P.γ₁ / P.β₁

/-- The susceptibles at which strain 2 is at equilibrium. -/
private noncomputable def v : ℝ := P.N * P.γ₂ / P.β₂

/-- The share of strain-2 immune individuals still susceptible to strain 1. -/
private def a : ℝ := 1 - P.ε

/-- The strain-1 immune at the candidate steady state with `R₂ = t`. -/
private noncomputable def r₁ (t : ℝ) : ℝ := P.v - P.u + P.a * t

/-- The determinant of the linear system for `(I₁, I₂)`. -/
private noncomputable def det (t : ℝ) : ℝ :=
  P.γ₁ * P.γ₂ - P.β₁ / P.N * (P.β₂ / P.N) * P.a * t * P.r₁ t

/-- The strain-1 infected at the candidate steady state. -/
private noncomputable def j₁ (t : ℝ) : ℝ :=
  P.r₁ t * (P.σ₁ * P.γ₂ + P.β₂ / P.N * P.σ₂ * t) / P.det t

/-- The strain-2 infected at the candidate steady state. -/
private noncomputable def j₂ (t : ℝ) : ℝ :=
  t * (P.γ₁ * P.σ₂ + P.β₁ / P.N * P.a * P.σ₁ * P.r₁ t) / P.det t

/-- The excess population of the candidate steady state. -/
private noncomputable def g (t : ℝ) : ℝ := P.j₁ t + P.j₂ t + t + P.v - P.N

/-- The positivity assumptions on the parameters. -/
private structure Pos : Prop where
  N : 0 < P.N
  β₁ : 0 < P.β₁
  β₂ : 0 < P.β₂
  γ₁ : 0 < P.γ₁
  γ₂ : 0 < P.γ₂
  σ₁ : 0 < P.σ₁
  σ₂ : 0 < P.σ₂
  ε₀ : 0 ≤ P.ε
  ε₁ : P.ε ≤ 1

variable {P}

private lemma Pos.u_pos (h : P.Pos) : 0 < P.u := div_pos (mul_pos h.N h.γ₁) h.β₁

private lemma Pos.v_pos (h : P.Pos) : 0 < P.v := div_pos (mul_pos h.N h.γ₂) h.β₂

private lemma Pos.a_nonneg (h : P.Pos) : 0 ≤ P.a := by simp only [a]; linarith [h.ε₁]

private lemma Pos.a_le (h : P.Pos) : P.a ≤ 1 := by simp only [a]; linarith [h.ε₀]

private lemma Pos.b₁u (h : P.Pos) : P.β₁ / P.N * P.u = P.γ₁ := by
  simp only [u]; field_simp [h.N.ne', h.β₁.ne']

private lemma Pos.b₂v (h : P.Pos) : P.β₂ / P.N * P.v = P.γ₂ := by
  simp only [v]; field_simp [h.N.ne', h.β₂.ne']

/-- The determinant in terms of the susceptibles `u - a t`. -/
private lemma Pos.det_eq (h : P.Pos) (t : ℝ) :
    P.det t = P.β₁ / P.N * (P.β₂ / P.N) * (P.u - P.a * t) * (P.u + P.v - (P.u - P.a * t)) := by
  have h1 := h.b₁u
  have h2 := h.b₂v
  simp only [det, r₁]
  rw [← h1, ← h2]
  ring

private lemma Pos.det_pos (h : P.Pos) {t : ℝ} (ht : 0 ≤ t) (hS : 0 < P.u - P.a * t) :
    0 < P.det t := by
  rw [h.det_eq]
  have hb₁ : 0 < P.β₁ / P.N := div_pos h.β₁ h.N
  have hb₂ : 0 < P.β₂ / P.N := div_pos h.β₂ h.N
  have : 0 < P.u + P.v - (P.u - P.a * t) := by
    nlinarith [h.v_pos, h.a_nonneg]
  positivity

/-- The coordinates of a coexistence steady state, in terms of `t = R₂`. -/
private lemma Pos.of_isCoexistence (h : P.Pos) {x : State} (hx : P.IsCoexistence x) :
    0 < x.R₂ ∧ 0 < x.R₁ ∧ x.S = P.u - P.a * x.R₂ ∧ x.R₁ = P.r₁ x.R₂ ∧ 0 < P.u - P.a * x.R₂ ∧
      x.I₁ = P.j₁ x.R₂ ∧ x.I₂ = P.j₂ x.R₂ ∧ P.g x.R₂ = 0 := by
  obtain ⟨hS, hI₁, hI₂, hR₁, hR₂, hsum, hf⟩ := hx
  have hf₁ := congrArg State.I₁ hf
  have hf₂ := congrArg State.I₂ hf
  have hf₃ := congrArg State.R₁ hf
  have hf₄ := congrArg State.R₂ hf
  simp only [field] at hf₁ hf₂ hf₃ hf₄
  have hb₁ : 0 < P.β₁ / P.N := div_pos h.β₁ h.N
  have hb₂ : 0 < P.β₂ / P.N := div_pos h.β₂ h.N
  -- the two infection balances
  have e₁ : x.S + P.a * x.R₂ = P.u := by
    have h0 : (P.β₁ / P.N * (x.S + (1 - P.ε) * x.R₂) - P.β₁ / P.N * P.u) * x.I₁ = 0 := by
      rw [h.b₁u]; linear_combination hf₁
    have h1 : P.β₁ / P.N * ((x.S + (1 - P.ε) * x.R₂) - P.u) = 0 := by
      rcases mul_eq_zero.1 h0 with h' | h'
      · linear_combination h'
      · exact absurd h' hI₁.ne'
    have h2 := (mul_eq_zero.1 h1).resolve_left hb₁.ne'
    change x.S + (1 - P.ε) * x.R₂ = P.u
    linarith
  have e₂ : x.S + x.R₁ = P.v := by
    have h0 : (P.β₂ / P.N * (x.S + x.R₁) - P.β₂ / P.N * P.v) * x.I₂ = 0 := by
      rw [h.b₂v]; linear_combination hf₂
    have h1 : P.β₂ / P.N * ((x.S + x.R₁) - P.v) = 0 := by
      rcases mul_eq_zero.1 h0 with h' | h'
      · linear_combination h'
      · exact absurd h' hI₂.ne'
    have h2 := (mul_eq_zero.1 h1).resolve_left hb₂.ne'
    linarith
  have ha := h.a_nonneg
  have hf₄' : P.γ₂ * x.I₂ - P.σ₂ * x.R₂ - P.β₁ / P.N * P.a * x.R₂ * x.I₁ = 0 := hf₄
  -- `R₂ > 0` and `R₁ > 0`
  have hR₂' : 0 < x.R₂ := by
    rcases hR₂.lt_or_eq with h' | h'
    · exact h'
    · exfalso
      rw [← h'] at hf₄
      have : P.γ₂ * x.I₂ = 0 := by linear_combination hf₄
      exact (mul_pos h.γ₂ hI₂).ne' this
  have hR₁' : 0 < x.R₁ := by
    rcases hR₁.lt_or_eq with h' | h'
    · exact h'
    · exfalso
      rw [← h'] at hf₃
      have : P.γ₁ * x.I₁ = 0 := by linear_combination hf₃
      exact (mul_pos h.γ₁ hI₁).ne' this
  have eS : x.S = P.u - P.a * x.R₂ := by linarith
  have er₁ : x.R₁ = P.r₁ x.R₂ := by simp only [r₁]; linarith
  -- the determinant is positive
  have hdet : 0 < P.det x.R₂ := by
    have key : P.det x.R₂ * (x.I₁ * x.I₂) =
        P.σ₁ * x.R₁ * (P.σ₂ * x.R₂) + P.σ₁ * x.R₁ * (P.β₁ / P.N * P.a * x.R₂ * x.I₁) +
          P.β₂ / P.N * x.R₁ * x.I₂ * (P.σ₂ * x.R₂) := by
      simp only [det, ← er₁]
      linear_combination (P.γ₂ * x.I₂) * hf₃ +
        (P.σ₁ * x.R₁ + P.β₂ / P.N * x.R₁ * x.I₂) * hf₄'
    have hpos : 0 < P.σ₁ * x.R₁ * (P.σ₂ * x.R₂) + P.σ₁ * x.R₁ * (P.β₁ / P.N * P.a * x.R₂ * x.I₁) +
        P.β₂ / P.N * x.R₁ * x.I₂ * (P.σ₂ * x.R₂) := by
      have h1 : 0 < P.σ₁ * x.R₁ * (P.σ₂ * x.R₂) := by
        have := h.σ₁; have := h.σ₂; positivity
      have h2 : 0 ≤ P.σ₁ * x.R₁ * (P.β₁ / P.N * P.a * x.R₂ * x.I₁) := by
        have := h.σ₁; positivity
      have h3 : 0 ≤ P.β₂ / P.N * x.R₁ * x.I₂ * (P.σ₂ * x.R₂) := by
        have := h.σ₂; positivity
      linarith
    rw [← key] at hpos
    exact pos_of_mul_pos_left hpos (mul_pos hI₁ hI₂).le
  have hS' : 0 < P.u - P.a * x.R₂ := by
    rw [h.det_eq] at hdet
    by_contra hneg
    push Not at hneg
    have h3 : 0 ≤ P.u + P.v - (P.u - P.a * x.R₂) := by nlinarith [h.v_pos]
    have : P.β₁ / P.N * (P.β₂ / P.N) * (P.u - P.a * x.R₂) * (P.u + P.v - (P.u - P.a * x.R₂)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (mul_pos hb₁ hb₂).le hneg) h3
    linarith
  -- solving the linear system
  have eI₁ : x.I₁ = P.j₁ x.R₂ := by
    simp only [j₁]
    rw [eq_div_iff hdet.ne', ← er₁]
    simp only [det, ← er₁]
    linear_combination P.γ₂ * hf₃ + (P.β₂ / P.N * x.R₁) * hf₄'
  have eI₂ : x.I₂ = P.j₂ x.R₂ := by
    simp only [j₂]
    rw [eq_div_iff hdet.ne', ← er₁]
    simp only [det, ← er₁]
    linear_combination P.γ₁ * hf₄' + (P.β₁ / P.N * P.a * x.R₂) * hf₃
  refine ⟨hR₂', hR₁', eS, er₁, hS', eI₁, eI₂, ?_⟩
  simp only [g, ← eI₁, ← eI₂]
  linarith

/-- The candidate state with `R₂ = t` is a coexistence steady state when `t`, the strain-1
immune and the susceptibles are positive and the population adds up. -/
private lemma Pos.isCoexistence_of (h : P.Pos) {t : ℝ} (ht : 0 < t) (hr : 0 < P.r₁ t)
    (hS : 0 < P.u - P.a * t) (hg : P.g t = 0) :
    P.IsCoexistence ⟨P.u - P.a * t, P.j₁ t, P.j₂ t, P.r₁ t, t⟩ := by
  have hdet := h.det_pos ht.le hS
  have hd := hdet.ne'
  have hb₁ : 0 < P.β₁ / P.N := div_pos h.β₁ h.N
  have hb₂ : 0 < P.β₂ / P.N := div_pos h.β₂ h.N
  have ha := h.a_nonneg
  have hj₁ : 0 < P.j₁ t := by
    have := h.σ₁; have := h.σ₂; have := h.γ₂
    exact div_pos (by positivity) hdet
  have hj₂ : 0 < P.j₂ t := by
    have := h.σ₁; have := h.σ₂; have := h.γ₁
    exact div_pos (by positivity) hdet
  have e₁ := h.b₁u
  have e₂ := h.b₂v
  have fR₁ : P.γ₁ * P.j₁ t - P.σ₁ * P.r₁ t - P.β₂ / P.N * P.r₁ t * P.j₂ t = 0 := by
    simp only [j₁, j₂]
    field_simp
    simp only [det]
    ring
  have fR₂ : P.γ₂ * P.j₂ t - P.σ₂ * t - P.β₁ / P.N * P.a * t * P.j₁ t = 0 := by
    simp only [j₁, j₂]
    field_simp
    simp only [det]
    ring
  have fI₁ : P.β₁ / P.N * P.j₁ t * (P.u - P.a * t + P.a * t) - P.γ₁ * P.j₁ t = 0 := by
    rw [sub_add_cancel, mul_comm (P.β₁ / P.N * P.j₁ t), ← mul_assoc, mul_comm P.u, e₁]; ring
  have fI₂ : P.β₂ / P.N * P.j₂ t * (P.u - P.a * t + P.r₁ t) - P.γ₂ * P.j₂ t = 0 := by
    have : P.u - P.a * t + P.r₁ t = P.v := by simp only [r₁]; ring
    rw [this, mul_comm (P.β₂ / P.N * P.j₂ t), ← mul_assoc, mul_comm P.v, e₂]; ring
  refine ⟨hS.le, hj₁, hj₂, hr.le, ht.le, ?_, ?_⟩
  · have : P.j₁ t + P.j₂ t + t + P.v - P.N = 0 := hg
    simp only [r₁]
    linarith
  · have hsum : ∀ y : State, (P.field y).S =
        -((P.field y).I₁ + (P.field y).I₂ + (P.field y).R₁ + (P.field y).R₂) := by
      intro y; simp only [field]; ring
    have h1 : (P.field ⟨P.u - P.a * t, P.j₁ t, P.j₂ t, P.r₁ t, t⟩).I₁ = 0 := fI₁
    have h2 : (P.field ⟨P.u - P.a * t, P.j₁ t, P.j₂ t, P.r₁ t, t⟩).I₂ = 0 := fI₂
    have h3 : (P.field ⟨P.u - P.a * t, P.j₁ t, P.j₂ t, P.r₁ t, t⟩).R₁ = 0 := fR₁
    have h4 : (P.field ⟨P.u - P.a * t, P.j₁ t, P.j₂ t, P.r₁ t, t⟩).R₂ = 0 := fR₂
    ext
    · rw [hsum, h1, h2, h3, h4]; simp
    · exact h1
    · exact h2
    · exact h3
    · exact h4

/-- The excess population is strictly increasing in `t` while the candidate stays admissible. -/
private lemma Pos.g_lt (h : P.Pos) {t₁ t₂ : ℝ} (h0 : 0 ≤ t₁) (h12 : t₁ < t₂)
    (hr : 0 ≤ P.r₁ t₁) (hS : 0 < P.u - P.a * t₂) : P.g t₁ < P.g t₂ := by
  have ha := h.a_nonneg
  have hb₁ : 0 < P.β₁ / P.N := div_pos h.β₁ h.N
  have hb₂ : 0 < P.β₂ / P.N := div_pos h.β₂ h.N
  have hS₁ : 0 < P.u - P.a * t₁ := by nlinarith
  have hd₁ := h.det_pos h0 hS₁
  have hd₂ := h.det_pos (h0.trans h12.le) hS
  have hr12 : P.r₁ t₁ ≤ P.r₁ t₂ := by simp only [r₁]; nlinarith
  have hr₂ : 0 ≤ P.r₁ t₂ := hr.trans hr12
  have hmono : t₁ * P.r₁ t₁ ≤ t₂ * P.r₁ t₂ := mul_le_mul h12.le hr12 hr (h0.trans h12.le)
  have hdd : P.det t₂ ≤ P.det t₁ := by
    simp only [det]
    have : 0 ≤ P.β₁ / P.N * (P.β₂ / P.N) * P.a := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hmono this]
  have hσ₁ := h.σ₁; have hσ₂ := h.σ₂; have hγ₁ := h.γ₁; have hγ₂ := h.γ₂
  have ht₂ : 0 ≤ t₂ := h0.trans h12.le
  have hn₁ : ∀ t, 0 ≤ t → 0 ≤ P.σ₁ * P.γ₂ + P.β₂ / P.N * P.σ₂ * t := fun t ht =>
    add_nonneg (mul_nonneg hσ₁.le hγ₂.le) (mul_nonneg (mul_nonneg hb₂.le hσ₂.le) ht)
  have hn₂ : ∀ t, 0 ≤ P.r₁ t → 0 ≤ P.γ₁ * P.σ₂ + P.β₁ / P.N * P.a * P.σ₁ * P.r₁ t :=
    fun t ht => add_nonneg (mul_nonneg hγ₁.le hσ₂.le)
      (mul_nonneg (mul_nonneg (mul_nonneg hb₁.le ha) hσ₁.le) ht)
  have hj₁ : P.j₁ t₁ ≤ P.j₁ t₂ := by
    simp only [j₁]
    refine div_le_div₀ (mul_nonneg hr₂ (hn₁ t₂ ht₂)) ?_ hd₂ hdd
    refine mul_le_mul hr12 ?_ (hn₁ t₁ h0) hr₂
    have : 0 ≤ P.β₂ / P.N * P.σ₂ := mul_nonneg hb₂.le hσ₂.le
    nlinarith
  have hj₂ : P.j₂ t₁ ≤ P.j₂ t₂ := by
    simp only [j₂]
    refine div_le_div₀ (mul_nonneg ht₂ (hn₂ t₂ hr₂)) ?_ hd₂ hdd
    refine mul_le_mul h12.le ?_ (hn₂ t₁ hr) ht₂
    have : 0 ≤ P.β₁ / P.N * P.a * P.σ₁ := mul_nonneg (mul_nonneg hb₁.le ha) hσ₁.le
    nlinarith [mul_le_mul_of_nonneg_left hr12 this]
  simp only [g]
  linarith

/-- The excess population at `t = 0`, the strain-1-only end. -/
private lemma Pos.g_zero (h : P.Pos) : P.g 0 = (P.v - P.u) * P.σ₁ / P.γ₁ + P.v - P.N := by
  have hγ₁ := h.γ₁.ne'; have hγ₂ := h.γ₂.ne'
  simp only [g, j₁, j₂, det, r₁, mul_zero, zero_mul, sub_zero, add_zero, zero_div]
  field_simp

/-- The excess population where the strain-1 immune vanish, the strain-2-only end. -/
private lemma Pos.g_root (h : P.Pos) (ha : 0 < P.a) :
    P.g ((P.u - P.v) / P.a) =
      (P.u - P.v) / P.a * P.σ₂ / P.γ₂ + (P.u - P.v) / P.a + P.v - P.N := by
  have hγ₁ := h.γ₁.ne'; have hγ₂ := h.γ₂.ne'
  have hr : P.r₁ ((P.u - P.v) / P.a) = 0 := by
    simp only [r₁]; field_simp; ring
  simp only [g, j₁, j₂, det, hr, mul_zero, zero_mul, sub_zero, add_zero, zero_div, zero_add]
  field_simp

/-- With partial cross-protection, the excess population becomes positive as the susceptibles
tend to `0`. -/
private lemma Pos.exists_g_pos (h : P.Pos) (ha : 0 < P.a) :
    ∃ t, 0 < t ∧ (P.u - P.v) / P.a < t ∧ 0 < P.u - P.a * t ∧ 0 < P.g t := by
  have hu := h.u_pos; have hv := h.v_pos
  have hb₁ : 0 < P.β₁ / P.N := div_pos h.β₁ h.N
  have hb₂ : 0 < P.β₂ / P.N := div_pos h.β₂ h.N
  have hσ₁ := h.σ₁; have hσ₂ := h.σ₂; have hγ₁ := h.γ₁; have hγ₂ := h.γ₂; have hN := h.N
  set K := P.u * P.γ₁ * P.σ₂ / (2 * P.a * P.N * (P.β₁ / P.N) * (P.β₂ / P.N) * (P.u + P.v))
    with hK
  have hK0 : 0 < K := by positivity
  set s := min (P.u / 2) (min (P.v / 2) (K / 2)) with hs
  have hs0 : 0 < s := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hsu : s ≤ P.u / 2 := min_le_left _ _
  have hsv : s ≤ P.v / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hsK : s ≤ K / 2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨(P.u - s) / P.a, div_pos (by linarith) ha, ?_, ?_, ?_⟩
  · exact div_lt_div_of_pos_right (by linarith) ha
  · rw [mul_div_cancel₀ _ ha.ne']; linarith
  · set t := (P.u - s) / P.a with ht
    have hat : P.a * t = P.u - s := by rw [ht, mul_div_cancel₀ _ ha.ne']
    have ht0 : 0 < t := div_pos (by linarith) ha
    have hSt : 0 < P.u - P.a * t := by rw [hat]; linarith
    have hdet := h.det_pos ht0.le hSt
    have hr : 0 < P.r₁ t := by simp only [r₁]; rw [hat]; linarith
    have hj₁ : 0 ≤ P.j₁ t := by simp only [j₁]; positivity
    -- the determinant is small
    have hdet_eq : P.det t = P.β₁ / P.N * (P.β₂ / P.N) * s * (P.u + P.v - s) := by
      rw [h.det_eq, hat]; ring
    have hdet_le : P.N * P.det t < t * P.γ₁ * P.σ₂ := by
      rw [hdet_eq]
      have h1 : P.N * (P.β₁ / P.N * (P.β₂ / P.N) * s * (P.u + P.v - s)) ≤
          P.N * (P.β₁ / P.N * (P.β₂ / P.N)) * (P.u + P.v) * s := by
        have : 0 ≤ P.N * (P.β₁ / P.N * (P.β₂ / P.N)) * s := by positivity
        nlinarith
      have h2 : P.N * (P.β₁ / P.N * (P.β₂ / P.N)) * (P.u + P.v) * s <
          P.N * (P.β₁ / P.N * (P.β₂ / P.N)) * (P.u + P.v) * K := by
        have : 0 < P.N * (P.β₁ / P.N * (P.β₂ / P.N)) * (P.u + P.v) := by positivity
        nlinarith
      have h3 : P.N * (P.β₁ / P.N * (P.β₂ / P.N)) * (P.u + P.v) * K =
          P.u * P.γ₁ * P.σ₂ / (2 * P.a) := by
        have := h.β₁.ne'; have := h.β₂.ne'; have := hN.ne'; have := ha.ne'
        have : P.u + P.v ≠ 0 := by positivity
        rw [hK]; field_simp
      have h4 : P.u * P.γ₁ * P.σ₂ / (2 * P.a) ≤ t * P.γ₁ * P.σ₂ := by
        rw [div_le_iff₀ (by positivity)]
        have : P.u ≤ 2 * (P.a * t) := by rw [hat]; linarith
        nlinarith [mul_pos hγ₁ hσ₂]
      linarith
    have hj₂ : P.N < P.j₂ t := by
      simp only [j₂]
      rw [lt_div_iff₀ hdet]
      have : 0 ≤ t * (P.β₁ / P.N * P.a * P.σ₁ * P.r₁ t) := by positivity
      nlinarith
    simp only [g]
    linarith

/-- Without cross-protection loss (`ε = 1`), the excess population at `t = N` is positive. -/
private lemma Pos.g_pos_of_a_eq_zero (h : P.Pos) (ha : P.a = 0) (huv : P.u < P.v) :
    0 < P.g P.N := by
  have hr : P.r₁ P.N = P.v - P.u := by simp only [r₁, ha, zero_mul, add_zero]
  have hdet : P.det P.N = P.γ₁ * P.γ₂ := by simp only [det, ha, mul_zero, zero_mul, sub_zero]
  have hσ₁ := h.σ₁; have hσ₂ := h.σ₂; have hγ₁ := h.γ₁; have hγ₂ := h.γ₂; have hN := h.N
  have hb₂ : 0 < P.β₂ / P.N := div_pos h.β₂ h.N
  have hvu : 0 ≤ P.v - P.u := by linarith
  have hj₁ : 0 ≤ P.j₁ P.N := by
    simp only [j₁, hr, hdet]
    exact div_nonneg (mul_nonneg hvu (by positivity)) (by positivity)
  have hj₂ : 0 ≤ P.j₂ P.N := by
    simp only [j₂, hr, hdet, ha]
    exact div_nonneg (mul_nonneg hN.le (add_nonneg (by positivity)
      (by simp))) (by positivity)
  simp only [g]
  linarith [h.v_pos]

/-- The excess population is continuous on an admissible interval. -/
private lemma Pos.continuousOn_g (h : P.Pos) {lo hi : ℝ} (hlo : 0 ≤ lo)
    (hS : 0 < P.u - P.a * hi) : ContinuousOn P.g (Icc lo hi) := by
  have hd : ∀ t ∈ Icc lo hi, P.det t ≠ 0 := fun t ht =>
    (h.det_pos (hlo.trans ht.1) (by nlinarith [ht.2, h.a_nonneg])).ne'
  have hdc : Continuous P.det := by unfold det r₁; fun_prop
  have hrc : Continuous P.r₁ := by unfold r₁; fun_prop
  have h1 : ContinuousOn P.j₁ (Icc lo hi) := by
    unfold j₁
    exact (hrc.mul (by fun_prop)).continuousOn.div hdc.continuousOn hd
  have h2 : ContinuousOn P.j₂ (Icc lo hi) := by
    unfold j₂
    exact ((continuous_id.mul (continuous_const.add (continuous_const.mul hrc)))).continuousOn.div
      hdc.continuousOn hd
  unfold g
  exact (((h1.add h2).add continuousOn_id).add continuousOn_const).sub continuousOn_const

/-! ### The four threshold conditions in terms of `u` and `v` -/

private lemma Pos.uβ₁ (h : P.Pos) : P.u * P.β₁ = P.N * P.γ₁ := by
  simp only [u]; field_simp [h.β₁.ne']

private lemma Pos.vβ₂ (h : P.Pos) : P.v * P.β₂ = P.N * P.γ₂ := by
  simp only [v]; field_simp [h.β₂.ne']

private lemma Pos.reproduction₁_iff (h : P.Pos) : 1 < P.reproduction₁ ↔ P.u < P.N := by
  rw [reproduction₁, one_lt_div h.γ₁, u, div_lt_iff₀ h.β₁]
  constructor <;> intro hh <;> nlinarith [h.N]

private lemma Pos.reproduction₂_iff (h : P.Pos) : 1 < P.reproduction₂ ↔ P.v < P.N := by
  rw [reproduction₂, one_lt_div h.γ₂, v, div_lt_iff₀ h.β₂]
  constructor <;> intro hh <;> nlinarith [h.N]

private lemma Pos.invasion₂₁_iff (h : P.Pos) :
    1 < P.invasion₂₁ ↔ P.v * (P.γ₁ + P.σ₁) < P.N * P.γ₁ + P.u * P.σ₁ := by
  have hγσ : 0 < P.γ₁ + P.σ₁ := by linarith [h.γ₁, h.σ₁]
  have e : P.invasion₂₁ = P.u * (P.β₁ + P.σ₁) / (P.v * (P.γ₁ + P.σ₁)) := by
    have := h.β₁.ne'; have := h.β₂.ne'; have := h.γ₁.ne'; have := h.γ₂.ne'; have := h.N.ne'
    have := hγσ.ne'
    simp only [invasion₂₁, reproduction₁, reproduction₂, u, v]
    field_simp
  rw [e, one_lt_div (mul_pos h.v_pos hγσ),
    show P.u * (P.β₁ + P.σ₁) = P.N * P.γ₁ + P.u * P.σ₁ by rw [mul_add, h.uβ₁]]

private lemma Pos.invasion₁₂_iff (h : P.Pos) :
    1 < P.invasion₁₂ ↔
      P.u * (P.γ₂ + P.σ₂) < P.v * (P.a * P.β₂ + (1 - P.a) * P.γ₂ + P.σ₂) := by
  have hγσ : 0 < P.γ₂ + P.σ₂ := by linarith [h.γ₂, h.σ₂]
  have e : P.invasion₁₂ = P.v * (P.a * P.β₂ + (1 - P.a) * P.γ₂ + P.σ₂) /
      (P.u * (P.γ₂ + P.σ₂)) := by
    have := h.β₁.ne'; have := h.β₂.ne'; have := h.γ₁.ne'; have := h.γ₂.ne'; have := h.N.ne'
    have := hγσ.ne'
    simp only [invasion₁₂, reproduction₁, reproduction₂, u, v, a]
    field_simp
    ring
  rw [e, one_lt_div (mul_pos h.u_pos hγσ)]

private lemma Pos.g_zero_neg_iff (h : P.Pos) :
    P.g 0 < 0 ↔ P.v * (P.γ₁ + P.σ₁) < P.N * P.γ₁ + P.u * P.σ₁ := by
  have e : P.g 0 = ((P.v - P.u) * P.σ₁ + P.v * P.γ₁ - P.N * P.γ₁) / P.γ₁ := by
    rw [h.g_zero]; field_simp [h.γ₁.ne']
  rw [e, div_lt_iff₀ h.γ₁, zero_mul]
  constructor <;> intro hh <;> linarith

private lemma Pos.g_root_neg_iff (h : P.Pos) (ha : 0 < P.a) :
    P.g ((P.u - P.v) / P.a) < 0 ↔
      P.u * (P.γ₂ + P.σ₂) < P.v * (P.a * P.β₂ + (1 - P.a) * P.γ₂ + P.σ₂) := by
  have e : P.g ((P.u - P.v) / P.a) =
      ((P.u - P.v) * (P.σ₂ + P.γ₂) - P.a * P.γ₂ * (P.N - P.v)) / (P.a * P.γ₂) := by
    rw [h.g_root ha]; field_simp [h.γ₂.ne', ha.ne']; ring
  have hvβ := h.vβ₂
  rw [e, div_lt_iff₀ (mul_pos ha h.γ₂), zero_mul]
  constructor <;> intro hh <;> nlinarith

/-- **Coexistence of the two strains.** Let the population size and all transmission, recovery
and immunity-waning rates be positive and $\epsilon \in [0, 1]$. Then the two-strain model has a
steady state with nonnegative compartments summing to $N$ and with $I_1 > 0$ and $I_2 > 0$ if and
only if

$$\min\{\mathscr R_1, \mathscr R_2, \mathscr R_{12}, \mathscr R_{21}\} > 1,$$

and this coexistence state is unique whenever it exists.

Source: as stated on the repository page [Invasion reproduction numbers for two strains with
asymmetric temporary
immunity](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/multi-strain-models/two-strain-competition-with-asymmetric-temporary-immunity/invasion-reproduction-numbers-for-two-strains-with-asymmetric-temporary-immunity.md),
which credits [M. D. Johnston, B. Pell and D. A. Rubel, *A two-strain model of infectious
disease spread with asymmetric temporary immunity periods and partial cross-immunity*
(Theorems 1-3)][johnstonPellRubel2023twostrain] (not read; unverified). -/
theorem coexistence_iff (hN : 0 < P.N) (hβ₁ : 0 < P.β₁) (hβ₂ : 0 < P.β₂) (hγ₁ : 0 < P.γ₁)
    (hγ₂ : 0 < P.γ₂) (hσ₁ : 0 < P.σ₁) (hσ₂ : 0 < P.σ₂) (hε₀ : 0 ≤ P.ε) (hε₁ : P.ε ≤ 1) :
    ((∃ x, P.IsCoexistence x) ↔
      1 < min (min P.reproduction₁ P.reproduction₂) (min P.invasion₁₂ P.invasion₂₁)) ∧
    ∀ x y, P.IsCoexistence x → P.IsCoexistence y → x = y := by
  have h : P.Pos := ⟨hN, hβ₁, hβ₂, hγ₁, hγ₂, hσ₁, hσ₂, hε₀, hε₁⟩
  have hu := h.u_pos; have hv := h.v_pos; have ha := h.a_nonneg; have ha1 := h.a_le
  have hmin : 1 < min (min P.reproduction₁ P.reproduction₂) (min P.invasion₁₂ P.invasion₂₁) ↔
      P.u < P.N ∧ P.v < P.N ∧
        P.u * (P.γ₂ + P.σ₂) < P.v * (P.a * P.β₂ + (1 - P.a) * P.γ₂ + P.σ₂) ∧
        P.v * (P.γ₁ + P.σ₁) < P.N * P.γ₁ + P.u * P.σ₁ := by
    simp only [lt_min_iff, h.reproduction₁_iff, h.reproduction₂_iff, h.invasion₁₂_iff,
      h.invasion₂₁_iff, and_assoc]
  refine ⟨⟨fun ⟨x, hx⟩ => ?_, fun hc => ?_⟩, fun x y hx hy => ?_⟩
  · -- a coexistence state forces the four conditions
    obtain ⟨ht, hR₁, eS, er₁, hS, -, -, hg⟩ := h.of_isCoexistence hx
    obtain ⟨hS0, hI₁, hI₂, -, -, hsum, -⟩ := hx
    have huN : P.u < P.N := by
      have : P.a * x.R₂ ≤ x.R₂ := by nlinarith
      linarith
    have hvN : P.v < P.N := by
      have : x.S + x.R₁ = P.v := by rw [eS, er₁]; simp only [r₁]; ring
      linarith
    have hβγ₂ : P.γ₂ < P.β₂ := by
      have := h.vβ₂; nlinarith
    rw [hmin]
    refine ⟨huN, hvN, ?_⟩
    rcases lt_or_ge P.u P.v with huv | hvu
    · -- strain 1 has the larger reproduction number
      have hg0 : P.g 0 < 0 := by
        have hr0 : 0 ≤ P.r₁ 0 := by simp only [r₁, mul_zero, add_zero]; linarith
        have := h.g_lt le_rfl ht hr0 hS
        rwa [hg] at this
      refine ⟨?_, (h.g_zero_neg_iff).1 hg0⟩
      have : P.γ₂ + P.σ₂ ≤ P.a * P.β₂ + (1 - P.a) * P.γ₂ + P.σ₂ := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left this hv.le]
    · -- strain 2 has the larger reproduction number
      have hapos : 0 < P.a := by
        rcases ha.lt_or_eq with ha' | ha'
        · exact ha'
        · exfalso
          have : P.r₁ x.R₂ = P.v - P.u := by simp only [r₁, ← ha', zero_mul, add_zero]
          linarith [er₁ ▸ hR₁]
      have ht₀ : (P.u - P.v) / P.a < x.R₂ := by
        rw [div_lt_iff₀ hapos]
        have : 0 < P.r₁ x.R₂ := er₁ ▸ hR₁
        simp only [r₁] at this
        linarith
      have hr₀ : P.r₁ ((P.u - P.v) / P.a) = 0 := by
        simp only [r₁]; field_simp; ring
      have hgt : P.g ((P.u - P.v) / P.a) < 0 := by
        have := h.g_lt (div_nonneg (by linarith) hapos.le) ht₀ hr₀.ge hS
        rwa [hg] at this
      refine ⟨(h.g_root_neg_iff hapos).1 hgt, ?_⟩
      nlinarith [h.γ₁, h.σ₁]
  · -- the four conditions give a coexistence state
    rw [hmin] at hc
    obtain ⟨huN, hvN, h12, h21⟩ := hc
    rcases lt_or_ge P.u P.v with huv | hvu
    · have hg0 : P.g 0 < 0 := (h.g_zero_neg_iff).2 h21
      -- a point where the excess population is positive
      obtain ⟨T, hT0, hTS, hTg⟩ : ∃ T, 0 < T ∧ 0 < P.u - P.a * T ∧ 0 < P.g T := by
        rcases ha.lt_or_eq with ha' | ha'
        · obtain ⟨T, hT0, -, hTS, hTg⟩ := h.exists_g_pos ha'
          exact ⟨T, hT0, hTS, hTg⟩
        · refine ⟨P.N, hN, by rw [← ha', zero_mul, sub_zero]; exact hu, ?_⟩
          exact h.g_pos_of_a_eq_zero ha'.symm huv
      obtain ⟨t, ⟨ht0, htT⟩, hgt⟩ := intermediate_value_Icc hT0.le
        (h.continuousOn_g le_rfl hTS) ⟨hg0.le, hTg.le⟩
      have htpos : 0 < t := by
        rcases ht0.lt_or_eq with h' | h'
        · exact h'
        · rw [← h'] at hgt; linarith
      refine ⟨_, h.isCoexistence_of htpos ?_ ?_ hgt⟩
      · simp only [r₁]; nlinarith
      · nlinarith
    · have hapos : 0 < P.a := by
        rcases ha.lt_or_eq with ha' | ha'
        · exact ha'
        · exfalso
          rw [← ha'] at h12
          nlinarith [h.γ₂, h.σ₂]
      have hgt₀ : P.g ((P.u - P.v) / P.a) < 0 := (h.g_root_neg_iff hapos).2 h12
      obtain ⟨T, hT0, hTt, hTS, hTg⟩ := h.exists_g_pos hapos
      have ht₀0 : 0 ≤ (P.u - P.v) / P.a := div_nonneg (by linarith) hapos.le
      obtain ⟨t, ⟨ht0, htT⟩, hgt⟩ := intermediate_value_Icc hTt.le
        (h.continuousOn_g ht₀0 hTS) ⟨hgt₀.le, hTg.le⟩
      have htt₀ : (P.u - P.v) / P.a < t := by
        rcases ht0.lt_or_eq with h' | h'
        · exact h'
        · rw [← h'] at hgt; linarith
      refine ⟨_, h.isCoexistence_of (ht₀0.trans_lt htt₀) ?_ ?_ hgt⟩
      · simp only [r₁]
        have := (div_lt_iff₀ hapos).1 htt₀
        linarith
      · nlinarith
  · -- uniqueness
    obtain ⟨htx, hR₁x, eSx, er₁x, hSx, eI₁x, eI₂x, hgx⟩ := h.of_isCoexistence hx
    obtain ⟨hty, hR₁y, eSy, er₁y, hSy, eI₁y, eI₂y, hgy⟩ := h.of_isCoexistence hy
    have heq : x.R₂ = y.R₂ := by
      rcases lt_trichotomy x.R₂ y.R₂ with hlt | heq | hgt
      · have := h.g_lt htx.le hlt (er₁x ▸ hR₁x).le hSy
        linarith
      · exact heq
      · have := h.g_lt hty.le hgt (er₁y ▸ hR₁y).le hSx
        linarith
    ext
    · rw [eSx, eSy, heq]
    · rw [eI₁x, eI₁y, heq]
    · rw [eI₂x, eI₂y, heq]
    · rw [er₁x, er₁y, heq]
    · exact heq

/-- **Dependence of the invasion numbers on immunity.** Let the transmission rates
$\beta_1, \beta_2$, the recovery rates $\gamma_1, \gamma_2$ and the immunity-waning rate
$\sigma_2$ be positive.

1. If $\mathscr R_1 > 1$, then as a function of the immunity-waning rate $\sigma_1 \ge 0$ of
   strain 1, with the other parameters fixed, $\mathscr R_{21}$ is strictly decreasing, tends to
   $\mathscr R_2$ as $\sigma_1 \to 0^+$ and tends to $\mathscr R_2/\mathscr R_1$ as
   $\sigma_1 \to \infty$.
2. If $\mathscr R_2 > 1$, then as a function of the cross-protection $\epsilon \in [0, 1]$, with
   the other parameters fixed, $\mathscr R_{12}$ is strictly decreasing, with value
   $\mathscr R_1/\mathscr R_2$ at $\epsilon = 1$.

Including the waning rate $\sigma_1 = 0$ in part 1 is introduced here. The page states that strong
cross-protection ($\epsilon \to 1$) lowers $\mathscr R_{12}$ without a condition on
$\mathscr R_2$; part 2 is proved here for $\mathscr R_2 > 1$.

Source: Derived here from the repository page [Invasion reproduction numbers for two strains with
asymmetric temporary
immunity](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/multi-strain-models/two-strain-competition-with-asymmetric-temporary-immunity/invasion-reproduction-numbers-for-two-strains-with-asymmetric-temporary-immunity.md),
which credits [M. D. Johnston, B. Pell and D. A. Rubel, *A two-strain model of infectious
disease spread with asymmetric temporary immunity periods and partial cross-immunity*
(Theorems 1-3)][johnstonPellRubel2023twostrain] (not read; unverified). -/
theorem invasion_monotone (hβ₁ : 0 < P.β₁) (hβ₂ : 0 < P.β₂) (hγ₁ : 0 < P.γ₁)
    (hγ₂ : 0 < P.γ₂) (hσ₂ : 0 < P.σ₂) :
    (1 < P.reproduction₁ →
      StrictAntiOn (fun σ => ({P with σ₁ := σ} : Params).invasion₂₁) (Ici 0) ∧
      Tendsto (fun σ => ({P with σ₁ := σ} : Params).invasion₂₁) (𝓝[>] 0)
        (𝓝 P.reproduction₂) ∧
      Tendsto (fun σ => ({P with σ₁ := σ} : Params).invasion₂₁) atTop
        (𝓝 (P.reproduction₂ / P.reproduction₁))) ∧
    (1 < P.reproduction₂ →
      StrictAntiOn (fun e => ({P with ε := e} : Params).invasion₁₂) (Icc 0 1) ∧
      ({P with ε := 1} : Params).invasion₁₂ = P.reproduction₁ / P.reproduction₂) := by
  have hR₁ : 0 < P.reproduction₁ := div_pos hβ₁ hγ₁
  have hR₂ : 0 < P.reproduction₂ := div_pos hβ₂ hγ₂
  have h21 : ∀ σ, ({P with σ₁ := σ} : Params).invasion₂₁ =
      P.reproduction₂ / P.reproduction₁ * ((P.β₁ + σ) / (P.γ₁ + σ)) := fun σ => rfl
  have h12 : ∀ e, ({P with ε := e} : Params).invasion₁₂ =
      P.reproduction₁ / P.reproduction₂ * (((1 - e) * P.β₂ + e * P.γ₂ + P.σ₂) / (P.γ₂ + P.σ₂)) :=
    fun e => rfl
  refine ⟨fun h1 => ⟨?_, ?_, ?_⟩, fun h2 => ⟨?_, ?_⟩⟩
  · -- strictly decreasing in the waning rate
    have hβγ : P.γ₁ < P.β₁ := by
      rw [reproduction₁, lt_div_iff₀ hγ₁, one_mul] at h1; exact h1
    intro σ hσ τ hτ hστ
    simp only [mem_Ici] at hσ hτ
    simp only [h21]
    refine mul_lt_mul_of_pos_left ?_ (div_pos hR₂ hR₁)
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  · -- the limit at zero
    have hc : ContinuousAt (fun σ : ℝ => P.reproduction₂ / P.reproduction₁ *
        ((P.β₁ + σ) / (P.γ₁ + σ))) 0 :=
      continuousAt_const.mul ((continuousAt_const.add continuousAt_id).div
        (continuousAt_const.add continuousAt_id) (by simp only [add_zero, ne_eq]; exact hγ₁.ne'))
    have hval : P.reproduction₂ / P.reproduction₁ * ((P.β₁ + 0) / (P.γ₁ + 0)) =
        P.reproduction₂ := by
      simp only [add_zero, reproduction₁]
      field_simp
    have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rw [hval] at this
    simpa only [h21] using this
  · -- the limit at infinity
    have h1' : Tendsto (fun σ : ℝ => (P.β₁ + σ) / (P.γ₁ + σ)) atTop (𝓝 1) := by
      have e : ∀ᶠ σ in atTop, (P.β₁ + σ) / (P.γ₁ + σ) = 1 + (P.β₁ - P.γ₁) / (P.γ₁ + σ) := by
        filter_upwards [eventually_gt_atTop (-P.γ₁)] with σ hσ
        have : P.γ₁ + σ ≠ 0 := by linarith
        field_simp
        ring
      have hlim : Tendsto (fun σ : ℝ => 1 + (P.β₁ - P.γ₁) / (P.γ₁ + σ)) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
          (tendsto_atTop_add_const_left atTop P.γ₁ tendsto_id))
      rw [add_zero] at hlim
      exact hlim.congr' (e.mono fun σ h => h.symm)
    have := (tendsto_const_nhds (x := P.reproduction₂ / P.reproduction₁)).mul h1'
    rw [mul_one] at this
    simpa only [h21] using this
  · -- strictly decreasing in the cross-protection
    have hβγ : P.γ₂ < P.β₂ := by
      rw [reproduction₂, lt_div_iff₀ hγ₂, one_mul] at h2; exact h2
    intro e he f hf hef
    simp only [h12]
    refine mul_lt_mul_of_pos_left ?_ (div_pos hR₁ hR₂)
    rw [div_lt_div_iff_of_pos_right (by linarith)]
    nlinarith
  · -- full cross-protection
    rw [h12]
    have : P.γ₂ + P.σ₂ ≠ 0 := by linarith
    simp only [sub_self, zero_mul, one_mul, zero_add]
    rw [div_self this, mul_one]

end Params

end Domains.Biology.Epidemiology.AsymmetricImmunityTwoStrain

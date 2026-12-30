/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import MathlibExt.Probability.BranchingProcess.MultitypeGaltonWatson
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Matrix.Notation
import MathlibExt.LinearAlgebra.Matrix.SpectralRadiusMulComm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Order.Field

/-!
# The stress-structured SIR model

Hosts are susceptible in a normal state $S_N$ or a stressed state $S_S$, infected in the
physiological state in which they were infected ($I_N$, $I_S$), or recovered ($R$).

* `field`: the model.
* `diseaseFree_equilibrium_iff`: for $\mu > 0$ and $\alpha \ge 0$, the disease-free equilibrium
  $(\Lambda / (\alpha + \mu), \alpha \Lambda / (\mu (\alpha + \mu)), 0, 0, 0)$.
* `nextGeneration_R0_eq`: for $\Lambda \ge 0$, $\mu > 0$ and nonnegative other parameters, the
  next-generation matrices $F$, $V$ of the infected classes at the disease-free equilibrium and
  $\mathcal R_0 = \rho(F V^{-1}) = \mathcal R_{01} + \mathcal R_{02}$.
* `endemic_equilibrium_threshold`: for $\Lambda > 0$, $\mu > 0$, $\beta_N > 0$ and nonnegative
  other parameters, no endemic equilibrium when $\mathcal R_0 \le 1$ and exactly one when
  $\mathcal R_0 > 1$.
* `extinctionProb_threshold`: for $\Lambda > 0$, $\mu > 0$, $\beta_N > 0$, $\beta_S > 0$ and
  nonnegative other parameters, the two-type branching process of infected hosts near the
  disease-free state, its offspring generating functions, and its extinction probabilities, which
  are $(1, 1)$ when $\mathcal R_0 \le 1$ and the unique fixed point of the generating function in
  $(0, 1)^2$ when $\mathcal R_0 > 1$.

## Conventions

A state is a vector of `Fin 5 → ℝ` in the order $(S_N, S_S, I_N, I_S, R)$. In the branching
process, type `0` is a normal infected host and type `1` a stressed one, and an offspring vector
counts hosts of these two types.
-/

public section

noncomputable section

namespace Domains.Biology.Epidemiology.StressStructuredSIR

open Matrix MeasureTheory Set
open MathlibExt.Probability.MultitypeGaltonWatson (genFun extinctionProb isLeast_extinctionProb)
open MathlibExt.Biology.Epidemiology.NextGenerationMatrix (R0)

/-- **The stress-structured SIR model.** Hosts are susceptible in a normal state ($S_N$) or a
stressed state ($S_S$), infected in the physiological state in which they were infected ($I_N$,
$I_S$), or recovered ($R$). For real parameters $\Lambda$ (recruitment rate), $\alpha$ (stress
rate), $\mu$ (natural death rate), $\beta_N, \beta_S$ (transmission rates), $\gamma_N, \gamma_S$
(recovery rates) and $d_N, d_S$ (disease death rates), write $\lambda = \beta_N I_N + \beta_S I_S$
for the force of infection and $\nu_j = \gamma_j + \mu + d_j$ for $j \in \{N, S\}$. The model
maps a state $x = (S_N, S_S, I_N, I_S, R) \in \mathbb R^5$ to the right-hand side
$(\dot S_N, \dot S_S, \dot I_N, \dot I_S, \dot R)$ of

$$\dot S_N = \Lambda - (\alpha + \lambda + \mu) S_N, \qquad
\dot S_S = \alpha S_N - (\lambda + \mu) S_S,$$

$$\dot I_N = \lambda S_N - \nu_N I_N, \qquad \dot I_S = \lambda S_S - \nu_S I_S, \qquad
\dot R = \gamma_N I_N + \gamma_S I_S - \mu R.$$

The formula is taken for all real parameters and states, with no sign conditions. Recording a
state as a vector in this order is introduced here.

Source: as defined on the repository page [Stress-structured SIR model and outbreak
probability](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/stochastic-epidemic-models/stress-structured-epidemic-models/stress-structured-sir-model-and-outbreak-probability.md),
which credits [C. Djuikem and J. Arino, *Deterministic and stochastic infection dynamics in a
population subject to stress* (Proposition 3, Eq. for $\mathcal R_0$ (Section 2.2),
Theorem 7)][djuikem2026deterministic] (not read; unverified). -/
def field (Λ α μ βN βS γN γS dN dS : ℝ) (x : Fin 5 → ℝ) : Fin 5 → ℝ :=
  ![Λ - (α + (βN * x 2 + βS * x 3) + μ) * x 0,
    α * x 0 - (βN * x 2 + βS * x 3 + μ) * x 1,
    (βN * x 2 + βS * x 3) * x 0 - (γN + μ + dN) * x 2,
    (βN * x 2 + βS * x 3) * x 1 - (γS + μ + dS) * x 3,
    γN * x 2 + γS * x 3 - μ * x 4]

variable {Λ α μ βN βS γN γS dN dS : ℝ}

/-- **The disease-free equilibrium of the stress-structured SIR model.**
In the stress-structured SIR model, hosts enter the normal susceptible class $S_N$ at rate
$\Lambda$ and move to the stressed susceptible class $S_S$ at rate $\alpha$, and hosts of every
class die at the natural death rate $\mu$. A susceptible host is infected at rate
$\lambda = \beta_N I_N + \beta_S I_S$ and enters the infected class $I_N$ or $I_S$ of its own
state. An infected host of class $I_j$, $j \in \{N, S\}$, recovers into the class $R$ at rate
$\gamma_j$ and dies of the disease at rate $d_j$, so that it leaves $I_j$ at rate
$\nu_j = \gamma_j + \mu + d_j$:

$$\dot S_N = \Lambda - (\alpha + \lambda + \mu) S_N, \qquad
\dot S_S = \alpha S_N - (\lambda + \mu) S_S, \qquad \dot I_N = \lambda S_N - \nu_N I_N,$$

$$\dot I_S = \lambda S_S - \nu_S I_S, \qquad \dot R = \gamma_N I_N + \gamma_S I_S - \mu R.$$

A state is $x = (S_N, S_S, I_N, I_S, R) \in \mathbb R^5$.

Let the parameters be real, with $\mu > 0$ and $\alpha \ge 0$. A state is an equilibrium of the
model (all five right-hand sides vanish) with $I_N = I_S = 0$ if and only if it is
$(S_N^0, S_S^0, 0, 0, 0)$, where $S_N^0 = \Lambda / (\alpha + \mu)$ and
$S_S^0 = \alpha \Lambda / (\mu (\alpha + \mu))$. That it is the only equilibrium free of infection
is derived here.

Source: as stated on the repository page [Stress-structured SIR model and outbreak
probability](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/stochastic-epidemic-models/stress-structured-epidemic-models/stress-structured-sir-model-and-outbreak-probability.md),
which credits [C. Djuikem and J. Arino, *Deterministic and stochastic infection dynamics in a
population subject to stress* (Proposition 3, Eq. for $\mathcal R_0$ (Section 2.2),
Theorem 7)][djuikem2026deterministic] (not read; unverified). -/
theorem diseaseFree_equilibrium_iff (hμ : 0 < μ) (hα : 0 ≤ α) (x : Fin 5 → ℝ) :
    (field Λ α μ βN βS γN γS dN dS x = 0 ∧ x 2 = 0 ∧ x 3 = 0) ↔
      x = ![Λ / (α + μ), α * Λ / (μ * (α + μ)), 0, 0, 0] := by
  have hαμ : 0 < α + μ := by linarith
  constructor
  · rintro ⟨h, h2, h3⟩
    have e0 := congrFun h 0
    have e1 := congrFun h 1
    have e4 := congrFun h 4
    simp only [field, h2, h3, Matrix.cons_val, Pi.zero_apply] at e0 e1 e4
    have hx0 : x 0 = Λ / (α + μ) := by
      field_simp
      linarith
    have hx1 : x 1 = α * Λ / (μ * (α + μ)) := by
      rw [hx0] at e1
      field_simp
      field_simp at e1
      linarith
    have hx4 : x 4 = 0 := by
      have : μ * x 4 = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hμ.ne'
      · exact h
    funext i
    fin_cases i <;> simp [hx0, hx1, h2, h3, hx4]
  · rintro rfl
    refine ⟨?_, by simp, by simp⟩
    funext i
    fin_cases i <;> simp [field] <;> field_simp <;> ring

/-- **The basic reproduction number of the stress-structured SIR model.**
In the stress-structured SIR model, hosts enter the normal susceptible class $S_N$ at rate
$\Lambda$ and move to the stressed susceptible class $S_S$ at rate $\alpha$, and hosts of every
class die at the natural death rate $\mu$. A susceptible host is infected at rate
$\lambda = \beta_N I_N + \beta_S I_S$ and enters the infected class $I_N$ or $I_S$ of its own
state. An infected host of class $I_j$, $j \in \{N, S\}$, recovers into the class $R$ at rate
$\gamma_j$ and dies of the disease at rate $d_j$, so that it leaves $I_j$ at rate
$\nu_j = \gamma_j + \mu + d_j$:

$$\dot S_N = \Lambda - (\alpha + \lambda + \mu) S_N, \qquad
\dot S_S = \alpha S_N - (\lambda + \mu) S_S, \qquad \dot I_N = \lambda S_N - \nu_N I_N,$$

$$\dot I_S = \lambda S_S - \nu_S I_S, \qquad \dot R = \gamma_N I_N + \gamma_S I_S - \mu R.$$

A state is $x = (S_N, S_S, I_N, I_S, R) \in \mathbb R^5$.

Let $\Lambda \ge 0$, $\mu > 0$ and $\alpha \ge 0$, and let $\beta_N$, $\beta_S$, $\gamma_N$,
$\gamma_S$, $d_N$, $d_S$ be nonnegative. With the disease-free values
$S_N^0 = \Lambda / (\alpha + \mu)$ and $S_S^0 = \alpha \Lambda / (\mu (\alpha + \mu))$, let

$$F = \begin{pmatrix} \beta_N S_N^0 & \beta_S S_N^0 \\ \beta_N S_S^0 & \beta_S S_S^0
\end{pmatrix}, \qquad V = \begin{pmatrix} \nu_N & 0 \\ 0 & \nu_S \end{pmatrix}.$$

1. At every state with $S_N = S_N^0$ and $S_S = S_S^0$, the infected components of the model are
   $(\dot I_N, \dot I_S) = F (I_N, I_S) - V (I_N, I_S)$, where $F (I_N, I_S)$ is the vector of new
   infections $(\lambda S_N^0, \lambda S_S^0)$ and $V (I_N, I_S)$ that of the exits
   $(\nu_N I_N, \nu_S I_S)$.
2. The basic reproduction number $\mathcal R_0 = \rho(F V^{-1})$, the spectral radius (the largest
   modulus of a complex eigenvalue) of the next-generation matrix $F V^{-1}$, is

    $$\mathcal R_0 = \mathcal R_{01} + \mathcal R_{02} = \frac{\beta_N S_N^0}{\nu_N} +
    \frac{\beta_S S_S^0}{\nu_S}.$$

Source: as stated on the repository page [Stress-structured SIR model and outbreak
probability](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/stochastic-epidemic-models/stress-structured-epidemic-models/stress-structured-sir-model-and-outbreak-probability.md),
which credits [C. Djuikem and J. Arino, *Deterministic and stochastic infection dynamics in a
population subject to stress* (Eq. for $\mathcal R_0$
(Section 2.2))][djuikem2026deterministic] (not read; unverified). -/
theorem nextGeneration_R0_eq (hΛ : 0 ≤ Λ) (hμ : 0 < μ) (hα : 0 ≤ α) (hβN : 0 ≤ βN)
    (hβS : 0 ≤ βS) (hγN : 0 ≤ γN) (hγS : 0 ≤ γS) (hdN : 0 ≤ dN) (hdS : 0 ≤ dS) :
    let SN₀ := Λ / (α + μ)
    let SS₀ := α * Λ / (μ * (α + μ))
    let F : Matrix (Fin 2) (Fin 2) ℝ := !![βN * SN₀, βS * SN₀; βN * SS₀, βS * SS₀]
    let V : Matrix (Fin 2) (Fin 2) ℝ := !![γN + μ + dN, 0; 0, γS + μ + dS]
    (∀ x : Fin 5 → ℝ, x 0 = SN₀ → x 1 = SS₀ →
        ![field Λ α μ βN βS γN γS dN dS x 2, field Λ α μ βN βS γN γS dN dS x 3] =
          F *ᵥ ![x 2, x 3] - V *ᵥ ![x 2, x 3]) ∧
      R0 F V = βN * SN₀ / (γN + μ + dN) + βS * SS₀ / (γS + μ + dS) := by
  intro SN₀ SS₀ F V
  have hνN : 0 < γN + μ + dN := by linarith
  have hνS : 0 < γS + μ + dS := by linarith
  refine ⟨fun x h0 h1 => ?_, ?_⟩
  · funext i
    fin_cases i <;> simp [field, F, V, h0, h1] <;> ring
  · have hV : V⁻¹ = !![(γN + μ + dN)⁻¹, 0; 0, (γS + μ + dS)⁻¹] := by
      apply Matrix.inv_eq_left_inv
      ext i j
      fin_cases i <;> fin_cases j <;> simp [V, Matrix.mul_apply, Fin.sum_univ_two, hνN.ne',
        hνS.ne']
    let L : Matrix (Fin 2) Unit ℝ := Matrix.of fun i _ => ![SN₀, SS₀] i
    let B : Matrix Unit (Fin 2) ℝ :=
      Matrix.of fun _ j => ![βN / (γN + μ + dN), βS / (γS + μ + dS)] j
    have hLB : F * V⁻¹ = L * B := by
      rw [hV]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [F, L, B, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    have hr : 0 ≤ βN * SN₀ / (γN + μ + dN) + βS * SS₀ / (γS + μ + dS) := by
      have : 0 ≤ SN₀ := by positivity
      have : 0 ≤ SS₀ := by positivity
      positivity
    have hBL : B * L =
        (βN * SN₀ / (γN + μ + dN) + βS * SS₀ / (γS + μ + dS)) • (1 : Matrix Unit Unit ℝ) := by
      ext i j
      simp [B, L, Matrix.mul_apply, Fin.sum_univ_two]
      ring
    rw [R0, hLB, Matrix.map_mul, Matrix.spectralRadius_mul_comm, ← Matrix.map_mul, hBL]
    simpa [R0] using
      (MathlibExt.Biology.Epidemiology.NextGenerationMatrix.R0_smul_one_of_nonneg (ι := Unit)
        hr (γ := 1) one_pos)

/-- A continuous function, strictly decreasing on $[0, \infty)$, above $1$ at $0$ and below $1$
somewhere takes the value $1$ at exactly one positive point. -/
private theorem existsUnique_pos_eq_one {g : ℝ → ℝ} (hg : StrictAntiOn g (Ici 0))
    (hc : ContinuousOn g (Ici 0)) (h0 : 1 < g 0) {L : ℝ} (hL : 0 ≤ L) (hgL : g L < 1) :
    ∃! l, 0 < l ∧ g l = 1 := by
  obtain ⟨l, hl, hgl⟩ := intermediate_value_Icc' hL (hc.mono Icc_subset_Ici_self)
    ⟨hgL.le, h0.le⟩
  have hl0 : 0 < l := lt_of_le_of_ne hl.1 (by rintro rfl; linarith)
  refine ⟨l, ⟨hl0, hgl⟩, fun l' ⟨hl', hgl'⟩ => ?_⟩
  exact hg.injOn (mem_Ici.2 hl'.le) (mem_Ici.2 hl0.le) (hgl'.trans hgl.symm)

/-- **Endemic equilibria of the stress-structured SIR model.**
In the stress-structured SIR model, hosts enter the normal susceptible class $S_N$ at rate
$\Lambda$ and move to the stressed susceptible class $S_S$ at rate $\alpha$, and hosts of every
class die at the natural death rate $\mu$. A susceptible host is infected at rate
$\lambda = \beta_N I_N + \beta_S I_S$ and enters the infected class $I_N$ or $I_S$ of its own
state. An infected host of class $I_j$, $j \in \{N, S\}$, recovers into the class $R$ at rate
$\gamma_j$ and dies of the disease at rate $d_j$, so that it leaves $I_j$ at rate
$\nu_j = \gamma_j + \mu + d_j$:

$$\dot S_N = \Lambda - (\alpha + \lambda + \mu) S_N, \qquad
\dot S_S = \alpha S_N - (\lambda + \mu) S_S, \qquad \dot I_N = \lambda S_N - \nu_N I_N,$$

$$\dot I_S = \lambda S_S - \nu_S I_S, \qquad \dot R = \gamma_N I_N + \gamma_S I_S - \mu R.$$

A state is $x = (S_N, S_S, I_N, I_S, R) \in \mathbb R^5$.

Let $\Lambda > 0$, $\mu > 0$, $\alpha \ge 0$ and $\beta_N > 0$, and let $\beta_S$, $\gamma_N$,
$\gamma_S$, $d_N$, $d_S$ be nonnegative. Let
$\mathcal R_0 = \beta_N S_N^0 / \nu_N + \beta_S S_S^0 / \nu_S$, where
$S_N^0 = \Lambda / (\alpha + \mu)$ and $S_S^0 = \alpha \Lambda / (\mu (\alpha + \mu))$. Call a
state an endemic equilibrium when its five coordinates are nonnegative, the five right-hand sides
of the model vanish there, and $I_N + I_S > 0$. If $\mathcal R_0 \le 1$, there is no endemic
equilibrium; if $\mathcal R_0 > 1$, there is exactly one. This reading of endemic equilibria is
introduced here, and the absence of an endemic equilibrium when $\mathcal R_0 = 1$ is derived
here.

Source: as stated on the repository page [Stress-structured SIR model and outbreak
probability](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/stochastic-epidemic-models/stress-structured-epidemic-models/stress-structured-sir-model-and-outbreak-probability.md),
which credits [C. Djuikem and J. Arino, *Deterministic and stochastic infection dynamics in a
population subject to stress* (Proposition 3)][djuikem2026deterministic] (not read; unverified). -/
theorem endemic_equilibrium_threshold (hΛ : 0 < Λ) (hμ : 0 < μ) (hα : 0 ≤ α) (hβN : 0 < βN)
    (hβS : 0 ≤ βS) (hγN : 0 ≤ γN) (hγS : 0 ≤ γS) (hdN : 0 ≤ dN) (hdS : 0 ≤ dS) :
    let R₀ := βN * (Λ / (α + μ)) / (γN + μ + dN) +
      βS * (α * Λ / (μ * (α + μ))) / (γS + μ + dS)
    let E : Set (Fin 5 → ℝ) :=
      {x | (∀ j, 0 ≤ x j) ∧ field Λ α μ βN βS γN γS dN dS x = 0 ∧ 0 < x 2 + x 3}
    (R₀ ≤ 1 → E = ∅) ∧ (1 < R₀ → ∃! x, x ∈ E) := by
  intro R₀ E
  set νN := γN + μ + dN with hνN_def
  set νS := γS + μ + dS with hνS_def
  have hνN : 0 < νN := by linarith
  have hνS : 0 < νS := by linarith
  have hαμ : 0 < α + μ := by linarith
  -- the equilibrium with force of infection `l`, and the equation `G l = 1` it must satisfy
  let G : ℝ → ℝ := fun l => βN * Λ / (νN * (α + l + μ)) +
    βS * (α * Λ) / (νS * ((α + l + μ) * (l + μ)))
  let pt : ℝ → Fin 5 → ℝ := fun l =>
    ![Λ / (α + l + μ), α * Λ / ((α + l + μ) * (l + μ)), l * Λ / ((α + l + μ) * νN),
      l * (α * Λ) / ((α + l + μ) * (l + μ) * νS),
      (γN * (l * Λ / ((α + l + μ) * νN)) +
        γS * (l * (α * Λ) / ((α + l + μ) * (l + μ) * νS))) / μ]
  have hG0 : G 0 = R₀ := by
    simp only [G, R₀]
    field_simp
    ring
  have hGanti : StrictAntiOn G (Ici 0) := by
    intro a ha b hb hab
    simp only [mem_Ici] at ha hb
    have h1 : βN * Λ / (νN * (α + b + μ)) < βN * Λ / (νN * (α + a + μ)) := by
      apply div_lt_div_of_pos_left (by positivity) (by positivity)
      nlinarith
    have h2 : βS * (α * Λ) / (νS * ((α + b + μ) * (b + μ))) ≤
        βS * (α * Λ) / (νS * ((α + a + μ) * (a + μ))) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      have : (α + a + μ) * (a + μ) ≤ (α + b + μ) * (b + μ) := by nlinarith
      nlinarith
    simp only [G]
    linarith
  have hGcont : ContinuousOn G (Ici 0) := by
    intro l hl
    simp only [mem_Ici] at hl
    apply ContinuousAt.continuousWithinAt
    have h1 : νN * (α + l + μ) ≠ 0 := by positivity
    have h2 : νS * ((α + l + μ) * (l + μ)) ≠ 0 := by positivity
    simp only [G]
    fun_prop (disch := assumption)
  -- characterization of endemic equilibria
  have hE : ∀ x, x ∈ E ↔ ∃ l, 0 < l ∧ G l = 1 ∧ x = pt l := by
    intro x
    constructor
    · rintro ⟨hx, hf, hpos⟩
      set l := βN * x 2 + βS * x 3 with hl_def
      have e0 := congrFun hf 0
      have e1 := congrFun hf 1
      have e2 := congrFun hf 2
      have e3 := congrFun hf 3
      have e4 := congrFun hf 4
      simp only [field, Matrix.cons_val, Pi.zero_apply, ← hl_def] at e0 e1 e2 e3 e4
      have hl0 : 0 ≤ l := by have := hx 2; have := hx 3; positivity
      have hlpos : 0 < l := by
        rcases hl0.lt_or_eq with h | h
        · exact h
        · exfalso
          rw [← h] at e2 e3
          have h2 : x 2 = 0 := by nlinarith
          have h3 : x 3 = 0 := by nlinarith
          linarith
      have hd : 0 < α + l + μ := by linarith
      have hx0 : x 0 = Λ / (α + l + μ) := by
        field_simp
        linarith
      have hx1 : x 1 = α * Λ / ((α + l + μ) * (l + μ)) := by
        rw [hx0] at e1
        field_simp at e1 ⊢
        linarith
      have hx2 : x 2 = l * Λ / ((α + l + μ) * νN) := by
        rw [hx0] at e2
        field_simp at e2 ⊢
        linarith
      have hx3 : x 3 = l * (α * Λ) / ((α + l + μ) * (l + μ) * νS) := by
        rw [hx1] at e3
        field_simp at e3 ⊢
        linarith
      have hx4 : x 4 = (γN * x 2 + γS * x 3) / μ := by
        field_simp
        linarith
      refine ⟨l, hlpos, ?_, ?_⟩
      · have hl : l = βN * x 2 + βS * x 3 := hl_def
        rw [hx2, hx3] at hl
        have : l * G l = l := by
          simp only [G]
          field_simp at hl ⊢
          linarith
        have := mul_left_cancel₀ hlpos.ne' (this.trans (mul_one l).symm)
        exact this
      · funext i
        fin_cases i <;> simp [pt, hx0, hx1, hx2, hx3, hx4]
    · rintro ⟨l, hl, hGl, rfl⟩
      have hd : 0 < α + l + μ := by linarith
      have p0 : pt l 0 = Λ / (α + l + μ) := rfl
      have p1 : pt l 1 = α * Λ / ((α + l + μ) * (l + μ)) := rfl
      have p2 : pt l 2 = l * Λ / ((α + l + μ) * νN) := rfl
      have p3 : pt l 3 = l * (α * Λ) / ((α + l + μ) * (l + μ) * νS) := rfl
      have p4 : pt l 4 = (γN * pt l 2 + γS * pt l 3) / μ := rfl
      have hsum : βN * pt l 2 + βS * pt l 3 = l := by
        rw [p2, p3]
        have : βN * (l * Λ / ((α + l + μ) * νN)) +
            βS * (l * (α * Λ) / ((α + l + μ) * (l + μ) * νS)) = l * G l := by
          simp only [G]
          field_simp
        rw [this, hGl, mul_one]
      have hfield : field Λ α μ βN βS γN γS dN dS (pt l) =
          ![Λ - (α + l + μ) * pt l 0, α * pt l 0 - (l + μ) * pt l 1,
            l * pt l 0 - νN * pt l 2, l * pt l 1 - νS * pt l 3,
            γN * pt l 2 + γS * pt l 3 - μ * pt l 4] := by
        unfold field
        rw [hsum]
      refine ⟨fun j => ?_, ?_, ?_⟩
      · fin_cases j <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, p0, p1, p2, p3, p4] <;>
          positivity
      · rw [hfield, p4, p0, p1, p2, p3]
        funext i
        fin_cases i <;> simp <;> field_simp <;> ring
      · rw [p2, p3]
        have : 0 < l * Λ / ((α + l + μ) * νN) := by positivity
        have : 0 ≤ l * (α * Λ) / ((α + l + μ) * (l + μ) * νS) := by positivity
        linarith
  refine ⟨fun hR => ?_, fun hR => ?_⟩
  · ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hx
    obtain ⟨l, hl, hGl, -⟩ := (hE x).1 hx
    have := hGanti (mem_Ici.2 le_rfl) (mem_Ici.2 hl.le) hl
    rw [hG0] at this
    linarith
  · -- `G` falls below `1` at `L = βN Λ / νN + βS α Λ / (νS μ)`
    set L := βN * Λ / νN + βS * (α * Λ) / (νS * μ) with hL_def
    have hL : 0 ≤ L := by positivity
    have hGL : G L < 1 := by
      have hb : G L ≤ L / (α + L + μ) := by
        simp only [G]
        have hd : 0 < α + L + μ := by linarith
        have h1 : βN * Λ / (νN * (α + L + μ)) = βN * Λ / νN / (α + L + μ) := by
          rw [div_div]
        have h2 : βS * (α * Λ) / (νS * ((α + L + μ) * (L + μ))) ≤
            βS * (α * Λ) / (νS * μ) / (α + L + μ) := by
          rw [div_div]
          apply div_le_div_of_nonneg_left (by positivity) (by positivity)
          nlinarith [mul_pos hνS hd]
        rw [h1]
        calc _ ≤ βN * Λ / νN / (α + L + μ) + βS * (α * Λ) / (νS * μ) / (α + L + μ) := by
              linarith
          _ = L / (α + L + μ) := by rw [hL_def, add_div]
      have : L / (α + L + μ) < 1 := by
        rw [div_lt_one (by linarith)]
        linarith
      linarith
    obtain ⟨l, ⟨hl, hGl⟩, huniq⟩ :=
      existsUnique_pos_eq_one hGanti hGcont (by rw [hG0]; exact hR) hL hGL
    refine ⟨pt l, (hE _).2 ⟨l, hl, hGl, rfl⟩, fun y hy => ?_⟩
    obtain ⟨l', hl', hGl', rfl⟩ := (hE y).1 hy
    rw [huniq l' ⟨hl', hGl'⟩]

/-- The fixed points in $[0, 1]^2$ of the offspring generating function of the two-type
branching process, in terms of the weighted survival probability. -/
private theorem fixedPoints {P Q a b n₁ n₂ : ℝ} (hP : 0 < P) (hQ : 0 ≤ Q) (ha : 0 < a)
    (hb : 0 < b) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) :
    let f : (Fin 2 → ℝ) → Fin 2 → ℝ := fun u =>
      ![(a * P * u 0 ^ 2 + a * Q * u 0 * u 1 + n₁) / (n₁ + a * (P + Q)),
        (b * Q * u 1 ^ 2 + b * P * u 0 * u 1 + n₂) / (n₂ + b * (P + Q))]
    (a * P / n₁ + b * Q / n₂ ≤ 1 → ∀ u ∈ Icc (0 : Fin 2 → ℝ) 1, f u = u → u = 1) ∧
      (1 < a * P / n₁ + b * Q / n₂ → ∃ v : Fin 2 → ℝ, (∀ j, 0 < v j ∧ v j < 1) ∧ f v = v ∧
        ∀ u ∈ Icc (0 : Fin 2 → ℝ) 1, f u = u → u = 1 ∨ u = v) := by
  intro f
  have hK : 0 < P + Q := by linarith
  have hD₁ : 0 < n₁ + a * (P + Q) := by positivity
  have hD₂ : 0 < n₂ + b * (P + Q) := by positivity
  let W : (Fin 2 → ℝ) → ℝ := fun u => P * (1 - u 0) + Q * (1 - u 1)
  have hfix : ∀ u, f u = u ↔ (1 - u 0) * (n₁ + a * W u) = a * W u ∧
      (1 - u 1) * (n₂ + b * W u) = b * W u := by
    intro u
    constructor
    · intro h
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
      rw [div_eq_iff hD₁.ne'] at h0
      rw [div_eq_iff hD₂.ne'] at h1
      refine ⟨?_, ?_⟩
      · simp only [W]
        linear_combination h0
      · simp only [W]
        linear_combination h1
    · rintro ⟨e0, e1⟩
      funext j
      fin_cases j
      · simp only [f, Fin.zero_eta, Matrix.cons_val_zero]
        rw [div_eq_iff hD₁.ne']
        simp only [W] at e0
        linear_combination e0
      · simp only [f, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        rw [div_eq_iff hD₂.ne']
        simp only [W] at e1
        linear_combination e1
  -- the weighted survival probability `w` of a fixed point solves `h w = 1` when positive
  let h : ℝ → ℝ := fun w => a * P / (n₁ + a * w) + b * Q / (n₂ + b * w)
  have h0 : h 0 = a * P / n₁ + b * Q / n₂ := by simp [h]
  have hanti : StrictAntiOn h (Ici 0) := by
    intro x hx y hy hxy
    simp only [mem_Ici] at hx hy
    have h1 : a * P / (n₁ + a * y) < a * P / (n₁ + a * x) :=
      div_lt_div_of_pos_left (by positivity) (by positivity) (by nlinarith)
    have h2 : b * Q / (n₂ + b * y) ≤ b * Q / (n₂ + b * x) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
    simp only [h]
    linarith
  have hcont : ContinuousOn h (Ici 0) := by
    intro w hw
    simp only [mem_Ici] at hw
    apply ContinuousAt.continuousWithinAt
    have h1 : n₁ + a * w ≠ 0 := by positivity
    have h2 : n₂ + b * w ≠ 0 := by positivity
    simp only [h]
    fun_prop (disch := assumption)
  have hK1 : h (P + Q) < 1 := by
    have h1 : a * P / (n₁ + a * (P + Q)) < P / (P + Q) := by
      rw [div_lt_div_iff₀ hD₁ hK]
      nlinarith
    have h2 : b * Q / (n₂ + b * (P + Q)) ≤ Q / (P + Q) := by
      rw [div_le_div_iff₀ hD₂ hK]
      nlinarith
    have h3 : P / (P + Q) + Q / (P + Q) = 1 := by
      rw [← add_div, div_self hK.ne']
    simp only [h]
    linarith
  -- a fixed point in `[0, 1]²` is `1` or has positive `W` with `h (W u) = 1`
  have hcases : ∀ u ∈ Icc (0 : Fin 2 → ℝ) 1, f u = u →
      u = 1 ∨ (0 < W u ∧ h (W u) = 1 ∧ 1 - u 0 = a * W u / (n₁ + a * W u) ∧
        1 - u 1 = b * W u / (n₂ + b * W u)) := by
    intro u hu hf
    obtain ⟨e0, e1⟩ := (hfix u).1 hf
    have hu0 : u 0 ≤ 1 := hu.2 0
    have hu1 : u 1 ≤ 1 := hu.2 1
    have hW : 0 ≤ W u := by simp only [W]; nlinarith
    rcases hW.lt_or_eq with hW | hW
    · right
      have hd₁ : 0 < n₁ + a * W u := by positivity
      have hd₂ : 0 < n₂ + b * W u := by positivity
      have hx : 1 - u 0 = a * W u / (n₁ + a * W u) := by
        rw [eq_div_iff hd₁.ne']
        exact e0
      have hy : 1 - u 1 = b * W u / (n₂ + b * W u) := by
        rw [eq_div_iff hd₂.ne']
        exact e1
      refine ⟨hW, ?_, hx, hy⟩
      have hWu : W u = P * (1 - u 0) + Q * (1 - u 1) := rfl
      rw [hx, hy] at hWu
      set w := W u with hw_def
      have key : P * (a * w / (n₁ + a * w)) + Q * (b * w / (n₂ + b * w)) = w * h w := by
        simp only [h]
        field_simp
      have : w * h w = w * 1 := by
        rw [mul_one, ← key, ← hWu]
      exact mul_left_cancel₀ hW.ne' this
    · left
      rw [← hW] at e0 e1
      have h0' : u 0 = 1 := by nlinarith
      have h1' : u 1 = 1 := by nlinarith
      funext j
      fin_cases j
      · simpa using h0'
      · simpa using h1'
  refine ⟨fun hR u hu hf => ?_, fun hR => ?_⟩
  · rcases hcases u hu hf with h1 | ⟨hW, hh, -⟩
    · exact h1
    · have := hanti (mem_Ici.2 le_rfl) (mem_Ici.2 hW.le) hW
      rw [h0] at this
      linarith
  · obtain ⟨w, ⟨hw, hhw⟩, huniq⟩ :=
      existsUnique_pos_eq_one hanti hcont (by rw [h0]; exact hR) hK.le hK1
    have hd₁ : 0 < n₁ + a * w := by positivity
    have hd₂ : 0 < n₂ + b * w := by positivity
    let v : Fin 2 → ℝ := ![1 - a * w / (n₁ + a * w), 1 - b * w / (n₂ + b * w)]
    have hv0 : v 0 = 1 - a * w / (n₁ + a * w) := rfl
    have hv1 : v 1 = 1 - b * w / (n₂ + b * w) := rfl
    have hWv : W v = w := by
      have : W v = w * h w := by
        simp only [W, hv0, hv1, h]
        field_simp
        ring
      rw [this, hhw, mul_one]
    refine ⟨v, fun j => ?_, ?_, fun u hu hf => ?_⟩
    · have hx : 0 < a * w / (n₁ + a * w) := by positivity
      have hx' : a * w / (n₁ + a * w) < 1 := by
        rw [div_lt_one hd₁]
        linarith
      have hy : 0 < b * w / (n₂ + b * w) := by positivity
      have hy' : b * w / (n₂ + b * w) < 1 := by
        rw [div_lt_one hd₂]
        linarith
      fin_cases j
      · simp only [Fin.zero_eta, hv0]
        constructor <;> linarith
      · simp only [Fin.mk_one, hv1]
        constructor <;> linarith
    · rw [hfix v, hWv, hv0, hv1]
      constructor
      · field_simp
        ring
      · field_simp
        ring
    · rcases hcases u hu hf with h1 | ⟨hW, hh, hx, hy⟩
      · exact Or.inl h1
      · right
        have hWw : W u = w := huniq (W u) ⟨hW, hh⟩
        rw [hWw] at hx hy
        funext j
        fin_cases j
        · simp only [Fin.zero_eta, hv0]
          linarith
        · simp only [Fin.mk_one, hv1]
          linarith

/-- The integral of a real function of an offspring vector against a three-atom law. -/
private theorem integral_three_atoms (g : (Fin 2 → ℕ) → ℝ) {p q r : ℝ} (hp : 0 ≤ p)
    (hq : 0 ≤ q) (hr : 0 ≤ r) (x y z : Fin 2 → ℕ) :
    ∫ t, g t ∂(ENNReal.ofReal p • Measure.dirac x + ENNReal.ofReal q • Measure.dirac y +
      ENNReal.ofReal r • Measure.dirac z) = p * g x + q * g y + r * g z := by
  have hi : ∀ (s : ℝ) (w : Fin 2 → ℕ), Integrable g (ENNReal.ofReal s • Measure.dirac w) :=
    fun _ _ => (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [integral_add_measure ((hi _ _).add_measure (hi _ _)) (hi _ _),
    integral_add_measure (hi _ _) (hi _ _)]
  simp [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal hp, ENNReal.toReal_ofReal hq,
    ENNReal.toReal_ofReal hr]

/-- The total mass of a three-atom law. -/
private theorem three_atoms_univ {p q r : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h : p + q + r = 1) (x y z : Fin 2 → ℕ) :
    IsProbabilityMeasure (ENNReal.ofReal p • Measure.dirac x + ENNReal.ofReal q • Measure.dirac y +
      ENNReal.ofReal r • Measure.dirac z) := by
  constructor
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, measure_univ,
    smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add hp hq, ← ENNReal.ofReal_add (by positivity) hr, h, ENNReal.ofReal_one]

/-- **Extinction probabilities of the stress-structured SIR model.** Let $\Lambda > 0$, $\mu > 0$,
$\alpha \ge 0$, $\beta_N > 0$ and $\beta_S > 0$, and let $\gamma_N$, $\gamma_S$, $d_N$, $d_S$ be
nonnegative. Write $S_N^0 = \Lambda / (\alpha + \mu)$ and
$S_S^0 = \alpha \Lambda / (\mu (\alpha + \mu))$ for the susceptible classes at the disease-free
equilibrium, $\nu_j = \gamma_j + \mu + d_j$ for $j \in \{N, S\}$,
$\mathcal R_0 = \beta_N S_N^0 / \nu_N + \beta_S S_S^0 / \nu_S$,
$D_N = \nu_N + \beta_N (S_N^0 + S_S^0)$ and $D_S = \nu_S + \beta_S (S_N^0 + S_S^0)$. In the
two-type Galton–Watson process of infected hosts, a host of type $N$ (normal) or $S$ (stressed) is
replaced in the next generation, independently of the others:

* a host of type $N$ by two hosts of type $N$ with probability $\beta_N S_N^0 / D_N$, by one host
  of each type with probability $\beta_N S_S^0 / D_N$, and by none with probability
  $\nu_N / D_N$;
* a host of type $S$ by two hosts of type $S$ with probability $\beta_S S_S^0 / D_S$, by one host
  of each type with probability $\beta_S S_N^0 / D_S$, and by none with probability
  $\nu_S / D_S$.

Then:

1. these offspring laws are probability laws, and their generating functions are, for all real
   $u_N, u_S$,

    $$f_N(u_N, u_S) = \frac{\beta_N S_N^0 u_N^2 + \beta_N S_S^0 u_N u_S + \nu_N}{D_N}, \qquad
    f_S(u_N, u_S) = \frac{\beta_S S_S^0 u_S^2 + \beta_S S_N^0 u_N u_S + \nu_S}{D_S};$$

2. the extinction probabilities $(q_N, q_S)$, where $q_j$ is the supremum over $k$ of the
   probability that the process started from one host of type $j$ has no host in generation $k$,
   form the least fixed point of $\mathbf f = (f_N, f_S)$ in $[0, 1]^2$ for the componentwise
   order;
3. if $\mathcal R_0 \le 1$, then $q_N = q_S = 1$;
4. if $\mathcal R_0 > 1$, then $0 < q_N < 1$ and $0 < q_S < 1$, and $(q_N, q_S)$ is the only
   fixed point of $\mathbf f$ in $(0, 1)^2$.

Source: as stated on the repository page [Stress-structured SIR model and outbreak
probability](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/stochastic-epidemic-models/stress-structured-epidemic-models/stress-structured-sir-model-and-outbreak-probability.md),
which credits [C. Djuikem and J. Arino, *Deterministic and stochastic infection dynamics in a
population subject to stress* (Theorem 7)][djuikem2026deterministic] (not read; unverified). -/
theorem extinctionProb_threshold (hΛ : 0 < Λ) (hμ : 0 < μ) (hα : 0 ≤ α) (hβN : 0 < βN)
    (hβS : 0 < βS) (hγN : 0 ≤ γN) (hγS : 0 ≤ γS) (hdN : 0 ≤ dN) (hdS : 0 ≤ dS) :
    let SN₀ := Λ / (α + μ)
    let SS₀ := α * Λ / (μ * (α + μ))
    let νN := γN + μ + dN
    let νS := γS + μ + dS
    let R₀ := βN * SN₀ / νN + βS * SS₀ / νS
    let DN := νN + βN * (SN₀ + SS₀)
    let DS := νS + βS * (SN₀ + SS₀)
    let f : (Fin 2 → ℝ) → Fin 2 → ℝ := fun u =>
      ![(βN * SN₀ * u 0 ^ 2 + βN * SS₀ * u 0 * u 1 + νN) / DN,
        (βS * SS₀ * u 1 ^ 2 + βS * SN₀ * u 0 * u 1 + νS) / DS]
    let ν : Fin 2 → Measure (Fin 2 → ℕ) :=
      ![ENNReal.ofReal (βN * SN₀ / DN) • Measure.dirac ![2, 0] +
          ENNReal.ofReal (βN * SS₀ / DN) • Measure.dirac ![1, 1] +
          ENNReal.ofReal (νN / DN) • Measure.dirac 0,
        ENNReal.ofReal (βS * SS₀ / DS) • Measure.dirac ![0, 2] +
          ENNReal.ofReal (βS * SN₀ / DS) • Measure.dirac ![1, 1] +
          ENNReal.ofReal (νS / DS) • Measure.dirac 0]
    (∀ j, IsProbabilityMeasure (ν j)) ∧ (∀ u, genFun ν u = f u) ∧
      IsLeast {u | u ∈ Icc (0 : Fin 2 → ℝ) 1 ∧ f u = u} (extinctionProb ν) ∧
      (R₀ ≤ 1 → extinctionProb ν = 1) ∧
      (1 < R₀ → (∀ j, 0 < extinctionProb ν j ∧ extinctionProb ν j < 1) ∧
        ∀ u : Fin 2 → ℝ, (∀ j, 0 < u j ∧ u j < 1) → f u = u → u = extinctionProb ν) := by
  intro SN₀ SS₀ νN νS R₀ DN DS f ν
  have hαμ : 0 < α + μ := by linarith
  have hSN : 0 < SN₀ := by positivity
  have hSS : 0 ≤ SS₀ := by positivity
  have hνN : 0 < νN := by simp only [νN]; linarith
  have hνS : 0 < νS := by simp only [νS]; linarith
  have hDN : 0 < DN := by simp only [DN]; positivity
  have hDS : 0 < DS := by simp only [DS]; positivity
  have hprob : ∀ j, IsProbabilityMeasure (ν j) := by
    intro j
    fin_cases j
    · exact three_atoms_univ (by positivity) (by positivity) (by positivity)
        (by simp only [DN]; field_simp; ring) _ _ _
    · exact three_atoms_univ (by positivity) (by positivity) (by positivity)
        (by simp only [DS]; field_simp; ring) _ _ _
  have hgen : ∀ u, genFun ν u = f u := by
    intro u
    funext j
    fin_cases j
    · simp only [Fin.zero_eta, genFun]
      rw [show ν 0 = ENNReal.ofReal (βN * SN₀ / DN) • Measure.dirac ![2, 0] +
          ENNReal.ofReal (βN * SS₀ / DN) • Measure.dirac ![1, 1] +
          ENNReal.ofReal (νN / DN) • Measure.dirac 0 from rfl,
        integral_three_atoms _ (by positivity) (by positivity) (by positivity)]
      simp [f, Fin.prod_univ_two]
      field_simp
    · simp only [Fin.mk_one, genFun]
      rw [show ν 1 = ENNReal.ofReal (βS * SS₀ / DS) • Measure.dirac ![0, 2] +
          ENNReal.ofReal (βS * SN₀ / DS) • Measure.dirac ![1, 1] +
          ENNReal.ofReal (νS / DS) • Measure.dirac 0 from rfl,
        integral_three_atoms _ (by positivity) (by positivity) (by positivity)]
      simp [f, Fin.prod_univ_two]
      field_simp
  have hleast : IsLeast {u | u ∈ Icc (0 : Fin 2 → ℝ) 1 ∧ f u = u} (extinctionProb ν) := by
    have := isLeast_extinctionProb ν
    rwa [show genFun ν = f from funext hgen] at this
  obtain ⟨hle, hgt⟩ := fixedPoints hSN hSS hβN hβS hνN hνS
  refine ⟨hprob, hgen, hleast, fun hR => hle hR _ hleast.1.1 hleast.1.2, fun hR => ?_⟩
  obtain ⟨v, hv, hfv, hall⟩ := hgt hR
  have hvI : v ∈ Icc (0 : Fin 2 → ℝ) 1 := ⟨fun j => (hv j).1.le, fun j => (hv j).2.le⟩
  have hqv : extinctionProb ν ≤ v := hleast.2 ⟨hvI, hfv⟩
  have hqeq : extinctionProb ν = v := by
    rcases hall _ hleast.1.1 hleast.1.2 with h1 | h2
    · exfalso
      have h0 := hqv 0
      rw [h1, Pi.one_apply] at h0
      linarith [(hv 0).2]
    · exact h2
  refine ⟨fun j => hqeq ▸ hv j, fun u hu hfu => ?_⟩
  rcases hall u ⟨fun j => (hu j).1.le, fun j => (hu j).2.le⟩ hfu with h1 | h2
  · exfalso
    have h0 := (hu 0).2
    rw [h1, Pi.one_apply] at h0
    exact lt_irrefl _ h0
  · rw [h2, hqeq]

end Domains.Biology.Epidemiology.StressStructuredSIR

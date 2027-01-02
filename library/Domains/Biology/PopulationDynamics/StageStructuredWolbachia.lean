/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.NextGenerationMatrix
import MathlibExt.LinearAlgebra.Matrix.TriangularHurwitz
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A stage-structured Wolbachia model: next-generation numbers, equilibria and `R₀`

`Domains.Biology.PopulationDynamics.StageStructuredWolbachia.Parameters` bundles the rates of a
model of uninfected and Wolbachia-infected mosquitoes, each tracked as eggs `E`, larvae and pupae
`L`, adult females `F` and adult males `M`, and
`Domains.Biology.PopulationDynamics.StageStructuredWolbachia.field` is its vector field. The
state is a vector indexed by `Fin 4 ⊕ Fin 4`: the infected compartments `E_w, L_w, F_w, M_w` are
`Sum.inl 0, …, Sum.inl 3` and the uninfected ones `E_u, L_u, F_u, M_u` are
`Sum.inr 0, …, Sum.inr 3`, matching the convention of
`MathlibExt.Biology.Epidemiology.NextGenerationMatrix` (infected compartments first).

The next-generation numbers are `G0u` and `G0w`. The proved results are:

* `field_infectionFreeEquilibrium`, `eq_infectionFreeEquilibrium`,
  `infectionFreeEquilibrium_nonneg_iff`: the infection-free equilibrium is an equilibrium; every
  nonzero equilibrium with no infected mosquitoes is it; and it is nonnegative and nonzero exactly
  when `G0u > 1`.
* `field_completeInfectionEquilibrium`, `eq_completeInfectionEquilibrium`,
  `completeInfectionEquilibrium_nonneg_iff`: when the maternal transmission fraction is `1`, the
  complete-infection equilibrium is an equilibrium; for every fraction, every nonzero equilibrium
  with no uninfected mosquitoes is it, and it is nonnegative and nonzero exactly when `G0w > 1`.
* `eq_zero_of_maternal_lt_one`: when the maternal transmission fraction is less than `1`, every
  equilibrium with no uninfected mosquitoes is the zero state.
* `newInfections_nonneg`, `transitions_isNonsingularMMatrix`, `R0_eq`, `G0w_div_G0u`: the
  new-infection matrix `newInfections` is nonnegative, the transition matrix `transitions` is a
  nonsingular M-matrix, and their basic reproduction number
  `MathlibExt.Biology.Epidemiology.NextGenerationMatrix.R0` is `G0w / G0u`, with an explicit
  formula.
-/

-- Main's `Domains.Biology.Epidemiology.ImpulsiveMosquitoReleases` studies the Wolbachia infection
-- frequency as one scalar equation under impulsive releases; it has no stage structure, mating
-- probability or next-generation numbers, so nothing there is reused here.

public section

namespace Domains.Biology.PopulationDynamics.StageStructuredWolbachia

open Matrix
open MathlibExt.Biology.Epidemiology.NextGenerationMatrix (R0)

/-- **Parameters of the stage-structured Wolbachia model.** The rates of a model of uninfected and
Wolbachia-infected mosquitoes: the egg-laying rates $\phi_u, \phi_w > 0$ of uninfected and
infected females; the maternal transmission fraction $v_w \in (0, 1]$; the fractions
$b_f, b_m > 0$ of emerging adults that are female and male, with $b_f + b_m = 1$; the emergence
rate $\psi > 0$ and the hatching rate $\delta > 0$; the death rates $\mu_{eu}, \mu_{ew} > 0$ of
uninfected and infected eggs, $\mu_l > 0$ of larvae and pupae, $\mu_{fu}, \mu_{fw} > 0$ of
uninfected and infected females and $\mu_{mu}, \mu_{mw} > 0$ of uninfected and infected males; and
the larval carrying capacity $K_l > 0$. Bundling these parameters and their constraints into one
type, with the rates, the fractions $b_f, b_m$ and $K_l$ positive, is introduced here.

Source: as defined on the repository page
[Next-generation numbers and bistability in a stage-structured Wolbachia model](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/population-dynamics/lotka-volterra-predator-prey-model/stage-structured-wolbachia-invasion-model/next-generation-numbers-and-bistability-in-a-stage-structured-wolbachia-model.md),
which credits [D. Florez, A. J. Young, K. J. Bernabé, J. M. Hyman and Z. Qu, *Modeling Sustained
Transmission of Wolbachia among Anopheles Mosquitoes: Implications for Malaria Control in Haiti*
(model (1)-(3))][florez2023modeling] (not read; unverified). -/
structure Parameters where
  φu : ℝ
  φw : ℝ
  vw : ℝ
  bf : ℝ
  bm : ℝ
  ψ : ℝ
  δ : ℝ
  μeu : ℝ
  μew : ℝ
  μl : ℝ
  μfu : ℝ
  μfw : ℝ
  μmu : ℝ
  μmw : ℝ
  Kl : ℝ
  φu_pos : 0 < φu
  φw_pos : 0 < φw
  vw_pos : 0 < vw
  vw_le_one : vw ≤ 1
  bf_pos : 0 < bf
  bm_pos : 0 < bm
  bf_add_bm : bf + bm = 1
  ψ_pos : 0 < ψ
  δ_pos : 0 < δ
  μeu_pos : 0 < μeu
  μew_pos : 0 < μew
  μl_pos : 0 < μl
  μfu_pos : 0 < μfu
  μfw_pos : 0 < μfw
  μmu_pos : 0 < μmu
  μmw_pos : 0 < μmw
  Kl_pos : 0 < Kl

-- The fields are introduced by the docstring of `Parameters`.
attribute [nolint docBlame] Parameters.φu Parameters.φw Parameters.vw Parameters.bf
  Parameters.bm Parameters.ψ Parameters.δ Parameters.μeu Parameters.μew Parameters.μl
  Parameters.μfu Parameters.μfw Parameters.μmu Parameters.μmw Parameters.Kl Parameters.φu_pos
  Parameters.φw_pos Parameters.vw_pos Parameters.vw_le_one Parameters.bf_pos Parameters.bm_pos
  Parameters.bf_add_bm Parameters.ψ_pos Parameters.δ_pos Parameters.μeu_pos Parameters.μew_pos
  Parameters.μl_pos Parameters.μfu_pos Parameters.μfw_pos Parameters.μmu_pos Parameters.μmw_pos
  Parameters.Kl_pos

variable (p : Parameters)

/-- **Vector field of the stage-structured Wolbachia model.** For the rates of the model (egg-laying
rates $\phi_u, \phi_w$, maternal transmission fraction $v_w$ with $v_u = 1 - v_w$, female and male
fractions $b_f, b_m$, emergence rate $\psi$, hatching rate $\delta$, death rates $\mu_{eu},
\mu_{ew}$ of eggs, $\mu_l$ of larvae and pupae, $\mu_{fu}, \mu_{fw}$ of females and $\mu_{mu},
\mu_{mw}$ of males, and larval carrying capacity $K_l$), let $E_j, L_j, F_j, M_j$ be the numbers
of eggs, larvae and pupae, adult females and adult males, uninfected for $j = u$ and infected for
$j = w$. The model is the system

$$
\begin{aligned}
\dot E_u &= \phi_u \mathcal M_u F_u + \phi_w v_u F_w - (\delta + \mu_{eu}) E_u, &
\dot E_w &= v_w \phi_w F_w - (\delta + \mu_{ew}) E_w, \\
\dot L_j &= \delta \mathcal K E_j - (\psi + \mu_l) L_j, &
\dot F_j &= b_f \psi L_j - \mu_{fj} F_j, \\
\dot M_j &= b_m \psi L_j - \mu_{mj} M_j &
&(j = u, w),
\end{aligned}
$$

where $\mathcal K = 1 - (L_u + L_w)/K_l$ is the larval crowding factor and
$\mathcal M_u = M_u/(M_u + M_w)$ is the probability that an uninfected female mates with an
uninfected male. This is its right-hand side, on states written as the vector
$(E_w, L_w, F_w, M_w, E_u, L_u, F_u, M_u)$ of $\mathbb{R}^8$ with the same formulas at every
vector. Writing the state this way, infected compartments first, is introduced here, and so is
reading $\mathcal M_u$ as $0$ when $M_u + M_w = 0$.

Source: as defined on the repository page
[Next-generation numbers and bistability in a stage-structured Wolbachia model](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/population-dynamics/lotka-volterra-predator-prey-model/stage-structured-wolbachia-invasion-model/next-generation-numbers-and-bistability-in-a-stage-structured-wolbachia-model.md),
which credits [D. Florez, A. J. Young, K. J. Bernabé, J. M. Hyman and Z. Qu, *Modeling Sustained
Transmission of Wolbachia among Anopheles Mosquitoes: Implications for Malaria Control in Haiti*
(model (1)-(3))][florez2023modeling] (not read; unverified). -/
noncomputable def field (x : Fin 4 ⊕ Fin 4 → ℝ) : Fin 4 ⊕ Fin 4 → ℝ :=
  Sum.elim
    ![p.vw * p.φw * x (.inl 2) - (p.δ + p.μew) * x (.inl 0),
      p.δ * (1 - (x (.inl 1) + x (.inr 1)) / p.Kl) * x (.inl 0) - (p.ψ + p.μl) * x (.inl 1),
      p.bf * p.ψ * x (.inl 1) - p.μfw * x (.inl 2),
      p.bm * p.ψ * x (.inl 1) - p.μmw * x (.inl 3)]
    ![p.φu * (x (.inr 3) / (x (.inr 3) + x (.inl 3))) * x (.inr 2) +
        p.φw * (1 - p.vw) * x (.inl 2) - (p.δ + p.μeu) * x (.inr 0),
      p.δ * (1 - (x (.inl 1) + x (.inr 1)) / p.Kl) * x (.inr 0) - (p.ψ + p.μl) * x (.inr 1),
      p.bf * p.ψ * x (.inr 1) - p.μfu * x (.inr 2),
      p.bm * p.ψ * x (.inr 1) - p.μmu * x (.inr 3)]

theorem field_inl (x : Fin 4 ⊕ Fin 4 → ℝ) (k : Fin 4) :
    field p x (.inl k) =
      ![p.vw * p.φw * x (.inl 2) - (p.δ + p.μew) * x (.inl 0),
        p.δ * (1 - (x (.inl 1) + x (.inr 1)) / p.Kl) * x (.inl 0) - (p.ψ + p.μl) * x (.inl 1),
        p.bf * p.ψ * x (.inl 1) - p.μfw * x (.inl 2),
        p.bm * p.ψ * x (.inl 1) - p.μmw * x (.inl 3)] k := by
  rw [field, Sum.elim_inl]

theorem field_inr (x : Fin 4 ⊕ Fin 4 → ℝ) (k : Fin 4) :
    field p x (.inr k) =
      ![p.φu * (x (.inr 3) / (x (.inr 3) + x (.inl 3))) * x (.inr 2) +
          p.φw * (1 - p.vw) * x (.inl 2) - (p.δ + p.μeu) * x (.inr 0),
        p.δ * (1 - (x (.inl 1) + x (.inr 1)) / p.Kl) * x (.inr 0) - (p.ψ + p.μl) * x (.inr 1),
        p.bf * p.ψ * x (.inr 1) - p.μfu * x (.inr 2),
        p.bm * p.ψ * x (.inr 1) - p.μmu * x (.inr 3)] k := by
  rw [field, Sum.elim_inr]

/-- **Next-generation number of uninfected mosquitoes in the stage-structured Wolbachia model.**
For the rates of the model (egg-laying rate $\phi_u$ of uninfected females, female fraction $b_f$
of emerging adults, emergence rate $\psi$, hatching rate $\delta$, death rates $\mu_{eu}$ of
uninfected eggs, $\mu_l$ of larvae and pupae and $\mu_{fu}$ of uninfected females), this is

$$
G_0^u = \frac{b_f \psi}{\psi + \mu_l} \cdot \frac{\delta}{\delta + \mu_{eu}} \cdot
\frac{\phi_u}{\mu_{fu}},
$$

which the page describes as the expected number of uninfected female offspring per uninfected
female per generation in a near-empty habitat.

Source: as defined on the repository page
[Next-generation numbers and bistability in a stage-structured Wolbachia model](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/population-dynamics/lotka-volterra-predator-prey-model/stage-structured-wolbachia-invasion-model/next-generation-numbers-and-bistability-in-a-stage-structured-wolbachia-model.md),
which credits [D. Florez, A. J. Young, K. J. Bernabé, J. M. Hyman and Z. Qu, *Modeling Sustained
Transmission of Wolbachia among Anopheles Mosquitoes: Implications for Malaria Control in Haiti*
(next-generation numbers (4)-(5))][florez2023modeling] (not read; unverified). -/
noncomputable def G0u : ℝ :=
  p.bf * p.ψ / (p.ψ + p.μl) * (p.δ / (p.δ + p.μeu)) * (p.φu / p.μfu)

/-- **Next-generation number of infected mosquitoes in the stage-structured Wolbachia model.** For
the rates of the model (egg-laying rate $\phi_w$ of infected females, maternal transmission
fraction $v_w$, female fraction $b_f$ of emerging adults, emergence rate $\psi$, hatching rate
$\delta$, death rates $\mu_{ew}$ of infected eggs, $\mu_l$ of larvae and pupae and $\mu_{fw}$ of
infected females), this is

$$
G_0^w = v_w \, \frac{b_f \psi}{\psi + \mu_l} \cdot \frac{\delta}{\delta + \mu_{ew}} \cdot
\frac{\phi_w}{\mu_{fw}},
$$

which the page describes as the expected number of infected female offspring per infected female
per generation in a near-empty habitat.

Source: as defined on the repository page
[Next-generation numbers and bistability in a stage-structured Wolbachia model](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/population-dynamics/lotka-volterra-predator-prey-model/stage-structured-wolbachia-invasion-model/next-generation-numbers-and-bistability-in-a-stage-structured-wolbachia-model.md),
which credits [D. Florez, A. J. Young, K. J. Bernabé, J. M. Hyman and Z. Qu, *Modeling Sustained
Transmission of Wolbachia among Anopheles Mosquitoes: Implications for Malaria Control in Haiti*
(next-generation numbers (4)-(5))][florez2023modeling] (not read; unverified). -/
noncomputable def G0w : ℝ :=
  p.vw * (p.bf * p.ψ / (p.ψ + p.μl)) * (p.δ / (p.δ + p.μew)) * (p.φw / p.μfw)

theorem G0u_eq : G0u p = p.bf * p.ψ / (p.ψ + p.μl) * (p.δ / (p.δ + p.μeu)) * (p.φu / p.μfu) := by
  rw [G0u]

theorem G0w_eq :
    G0w p = p.vw * (p.bf * p.ψ / (p.ψ + p.μl)) * (p.δ / (p.δ + p.μew)) * (p.φw / p.μfw) := by
  rw [G0w]

theorem G0u_pos : 0 < G0u p := by
  have := p.bf_pos; have := p.ψ_pos; have := p.μl_pos; have := p.δ_pos; have := p.μeu_pos
  have := p.φu_pos; have := p.μfu_pos
  rw [G0u_eq]; positivity

theorem G0w_pos : 0 < G0w p := by
  have := p.vw_pos; have := p.bf_pos; have := p.ψ_pos; have := p.μl_pos; have := p.δ_pos
  have := p.μew_pos; have := p.φw_pos; have := p.μfw_pos
  rw [G0w_eq]; positivity

/-- **Infection-free equilibrium of the stage-structured Wolbachia model.** For the rates of the
model (egg-laying rate $\phi_u$ of uninfected females, female and male fractions $b_f, b_m$,
emergence rate $\psi$, hatching rate $\delta$, death rates $\mu_{eu}$ of uninfected eggs,
$\mu_{fu}$ of uninfected females and $\mu_{mu}$ of uninfected males, larval carrying capacity
$K_l$), let $G_0^u$ be the next-generation number of uninfected mosquitoes. This is the state with
no infected mosquitoes, $E_w = L_w = F_w = M_w = 0$, and

$$
L_u^0 = K_l \Big(1 - \frac{1}{G_0^u}\Big), \quad F_u^0 = \frac{b_f \psi L_u^0}{\mu_{fu}}, \quad
M_u^0 = \frac{b_m \psi L_u^0}{\mu_{mu}}, \quad E_u^0 = \frac{\phi_u F_u^0}{\delta + \mu_{eu}}.
$$

Source: as defined on the repository page
[Next-generation numbers and bistability in a stage-structured Wolbachia model](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/population-dynamics/lotka-volterra-predator-prey-model/stage-structured-wolbachia-invasion-model/next-generation-numbers-and-bistability-in-a-stage-structured-wolbachia-model.md),
which credits [D. Florez, A. J. Young, K. J. Bernabé, J. M. Hyman and Z. Qu, *Modeling Sustained
Transmission of Wolbachia among Anopheles Mosquitoes: Implications for Malaria Control in Haiti*
(equilibria (6)-(9))][florez2023modeling] (not read; unverified). -/
noncomputable def infectionFreeEquilibrium : Fin 4 ⊕ Fin 4 → ℝ :=
  Sum.elim 0
    ![p.φu * (p.bf * p.ψ * (p.Kl * (1 - 1 / G0u p)) / p.μfu) / (p.δ + p.μeu),
      p.Kl * (1 - 1 / G0u p), p.bf * p.ψ * (p.Kl * (1 - 1 / G0u p)) / p.μfu,
      p.bm * p.ψ * (p.Kl * (1 - 1 / G0u p)) / p.μmu]

/-- **Complete-infection equilibrium of the stage-structured Wolbachia model.** For the rates of
the model (egg-laying rate $\phi_w$ of infected females, maternal transmission fraction $v_w$,
female and male fractions $b_f, b_m$, emergence rate $\psi$, hatching rate $\delta$, death rates
$\mu_{ew}$ of infected eggs, $\mu_{fw}$ of infected females and $\mu_{mw}$ of infected males,
larval carrying capacity $K_l$), let $G_0^w$ be the next-generation number of infected mosquitoes.
This is the state with no uninfected mosquitoes, $E_u = L_u = F_u = M_u = 0$, and

$$
L_w^c = K_l \Big(1 - \frac{1}{G_0^w}\Big), \quad F_w^c = \frac{b_f \psi L_w^c}{\mu_{fw}}, \quad
M_w^c = \frac{b_m \psi L_w^c}{\mu_{mw}}, \quad E_w^c = \frac{v_w \phi_w F_w^c}{\delta + \mu_{ew}}.
$$

With perfect maternal transmission, $v_w = 1$, it is an equilibrium of the model; writing it for
every $v_w$, with the factor $v_w$ in $E_w^c$, is introduced here.

Source: as defined on the repository page
[Next-generation numbers and bistability in a stage-structured Wolbachia model](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/population-dynamics/lotka-volterra-predator-prey-model/stage-structured-wolbachia-invasion-model/next-generation-numbers-and-bistability-in-a-stage-structured-wolbachia-model.md),
which credits [D. Florez, A. J. Young, K. J. Bernabé, J. M. Hyman and Z. Qu, *Modeling Sustained
Transmission of Wolbachia among Anopheles Mosquitoes: Implications for Malaria Control in Haiti*
(equilibria (6)-(9))][florez2023modeling] (not read; unverified). -/
noncomputable def completeInfectionEquilibrium : Fin 4 ⊕ Fin 4 → ℝ :=
  Sum.elim
    ![p.vw * p.φw * (p.bf * p.ψ * (p.Kl * (1 - 1 / G0w p)) / p.μfw) / (p.δ + p.μew),
      p.Kl * (1 - 1 / G0w p), p.bf * p.ψ * (p.Kl * (1 - 1 / G0w p)) / p.μfw,
      p.bm * p.ψ * (p.Kl * (1 - 1 / G0w p)) / p.μmw] 0

theorem infectionFreeEquilibrium_inl (k : Fin 4) : infectionFreeEquilibrium p (.inl k) = 0 := by
  rw [infectionFreeEquilibrium, Sum.elim_inl, Pi.zero_apply]

theorem infectionFreeEquilibrium_inr (k : Fin 4) :
    infectionFreeEquilibrium p (.inr k) =
      ![p.φu * (p.bf * p.ψ * (p.Kl * (1 - 1 / G0u p)) / p.μfu) / (p.δ + p.μeu),
        p.Kl * (1 - 1 / G0u p), p.bf * p.ψ * (p.Kl * (1 - 1 / G0u p)) / p.μfu,
        p.bm * p.ψ * (p.Kl * (1 - 1 / G0u p)) / p.μmu] k := by
  rw [infectionFreeEquilibrium, Sum.elim_inr]

theorem completeInfectionEquilibrium_inl (k : Fin 4) :
    completeInfectionEquilibrium p (.inl k) =
      ![p.vw * p.φw * (p.bf * p.ψ * (p.Kl * (1 - 1 / G0w p)) / p.μfw) / (p.δ + p.μew),
        p.Kl * (1 - 1 / G0w p), p.bf * p.ψ * (p.Kl * (1 - 1 / G0w p)) / p.μfw,
        p.bm * p.ψ * (p.Kl * (1 - 1 / G0w p)) / p.μmw] k := by
  rw [completeInfectionEquilibrium, Sum.elim_inl]

theorem completeInfectionEquilibrium_inr (k : Fin 4) :
    completeInfectionEquilibrium p (.inr k) = 0 := by
  rw [completeInfectionEquilibrium, Sum.elim_inr, Pi.zero_apply]

theorem G0u_mul : G0u p * (p.μfu * (p.δ + p.μeu) * (p.ψ + p.μl)) = p.bf * p.ψ * p.δ * p.φu := by
  have := p.μfu_pos; have := p.δ_pos; have := p.μeu_pos; have := p.ψ_pos; have := p.μl_pos
  rw [G0u_eq]; field_simp

theorem G0w_mul :
    G0w p * (p.μfw * (p.δ + p.μew) * (p.ψ + p.μl)) = p.vw * p.bf * p.ψ * p.δ * p.φw := by
  have := p.μfw_pos; have := p.δ_pos; have := p.μew_pos; have := p.ψ_pos; have := p.μl_pos
  rw [G0w_eq]; field_simp

/-! ### Equilibria -/

theorem field_infectionFreeEquilibrium : field p (infectionFreeEquilibrium p) = 0 := by
  have hG := (G0u_pos p).ne'
  have := p.δ_pos; have := p.μeu_pos; have := p.μfu_pos; have := p.μmu_pos; have := p.ψ_pos
  have := p.μl_pos; have := p.bm_pos; have hK := p.Kl_pos.ne'
  have hGm := G0u_mul p
  funext i
  rcases i with k | k <;> fin_cases k <;>
    simp only [field_inl, field_inr, infectionFreeEquilibrium_inl, infectionFreeEquilibrium_inr,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.zero_apply, mul_zero, add_zero, zero_add, sub_self]
  all_goals
    set L := p.Kl * (1 - 1 / G0u p) with hL
    clear_value L
  · by_cases hL0 : L = 0
    · rw [hL0]; simp
    · have hM : p.bm * p.ψ * L / p.μmu ≠ 0 := by positivity
      rw [div_self hM]
      field_simp
      ring
  · have h1 : 1 - L / p.Kl = 1 / G0u p := by rw [hL]; field_simp; ring
    rw [h1]
    field_simp
    linear_combination (-L) * hGm
  · field_simp; ring
  · field_simp; ring

theorem eq_infectionFreeEquilibrium {x : Fin 4 ⊕ Fin 4 → ℝ} (hx : field p x = 0)
    (hw : ∀ k, x (.inl k) = 0) (h0 : x ≠ 0) : x = infectionFreeEquilibrium p := by
  have hG := (G0u_pos p).ne'
  have := p.δ_pos; have := p.μeu_pos; have := p.μfu_pos; have := p.μmu_pos; have := p.ψ_pos
  have := p.μl_pos; have := p.bm_pos; have := p.bf_pos; have := p.φu_pos
  have hK := p.Kl_pos.ne'
  have hGm := G0u_mul p
  have e : ∀ k, field p x (.inr k) = 0 := fun k => congrFun hx (.inr k)
  have e0 := e 0; have e1 := e 1; have e2 := e 2; have e3 := e 3
  simp only [field_inr, hw, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    mul_zero, add_zero, zero_add] at e0 e1 e2 e3
  have hM : x (.inr 3) = p.bm * p.ψ * x (.inr 1) / p.μmu := by field_simp; linarith
  have hF : x (.inr 2) = p.bf * p.ψ * x (.inr 1) / p.μfu := by field_simp; linarith
  by_cases hL : x (.inr 1) = 0
  · exfalso
    apply h0
    have hE : x (.inr 0) = 0 := by
      rw [hM, hF, hL] at e0
      simp only [mul_zero, zero_div, div_zero, zero_sub, neg_eq_zero, mul_eq_zero] at e0
      rcases e0 with h | h
      · linarith
      · exact h
    funext i
    rcases i with k | k
    · exact hw k
    · fin_cases k
      · exact hE
      · exact hL
      · simp [hF, hL]
      · simp [hM, hL]
  · have hMne : x (.inr 3) ≠ 0 := by rw [hM]; positivity
    rw [div_self hMne, mul_one] at e0
    have hE : x (.inr 0) = p.φu * x (.inr 2) / (p.δ + p.μeu) := by field_simp; linarith
    rw [hE, hF] at e1
    have hL' : x (.inr 1) = p.Kl * (1 - 1 / G0u p) := by
      have key : (G0u p * (p.Kl - x (.inr 1)) - p.Kl) * x (.inr 1) = 0 := by
        field_simp at e1
        have hP : p.μfu * (p.δ + p.μeu) * (p.ψ + p.μl) ≠ 0 := by positivity
        refine (mul_eq_zero.mp ?_).resolve_left hP
        linear_combination e1 + (x (.inr 1) * (p.Kl - x (.inr 1))) * hGm
      rcases mul_eq_zero.mp key with h | h
      · field_simp; linarith
      · exact absurd h hL
    funext i
    rcases i with k | k
    · rw [hw k, infectionFreeEquilibrium_inl]
    · fin_cases k <;>
        simp only [infectionFreeEquilibrium_inr, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      · rw [hE, hF, hL']
      · exact hL'
      · rw [hF, hL']
      · rw [hM, hL']

theorem infectionFreeEquilibrium_nonneg_iff :
    ((∀ i, 0 ≤ infectionFreeEquilibrium p i) ∧ infectionFreeEquilibrium p ≠ 0) ↔ 1 < G0u p := by
  have hG := G0u_pos p
  have := p.δ_pos; have := p.μeu_pos; have := p.μfu_pos; have := p.μmu_pos; have := p.ψ_pos
  have := p.bm_pos; have := p.bf_pos; have := p.φu_pos; have hK := p.Kl_pos
  constructor
  · rintro ⟨hnn, hne⟩
    by_contra hle
    push Not at hle
    have hL : p.Kl * (1 - 1 / G0u p) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hK.le (by rw [sub_nonpos, le_div_iff₀ hG]; linarith)
    have hL0 : p.Kl * (1 - 1 / G0u p) = 0 := le_antisymm hL (by
      simpa [infectionFreeEquilibrium_inr] using hnn (.inr 1))
    apply hne
    funext i
    rcases i with k | k
    · exact infectionFreeEquilibrium_inl p k
    · fin_cases k <;>
        simp only [infectionFreeEquilibrium_inr, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.zero_apply, hL0,
          mul_zero, zero_div]
  · intro h1
    have hL : 0 < p.Kl * (1 - 1 / G0u p) :=
      mul_pos hK (by rw [sub_pos, div_lt_one hG]; exact h1)
    refine ⟨fun i => ?_, fun h => ?_⟩
    · rcases i with k | k
      · rw [infectionFreeEquilibrium_inl]
      · fin_cases k <;>
          simp only [infectionFreeEquilibrium_inr, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> positivity
    · have := congrFun h (.inr 1)
      simp only [infectionFreeEquilibrium_inr, Matrix.cons_val_one, Matrix.cons_val_zero,
        Pi.zero_apply] at this
      linarith

theorem field_completeInfectionEquilibrium (hvw : p.vw = 1) :
    field p (completeInfectionEquilibrium p) = 0 := by
  have hG := (G0w_pos p).ne'
  have := p.δ_pos; have := p.μew_pos; have := p.μfw_pos; have := p.μmw_pos; have := p.ψ_pos
  have := p.μl_pos; have hK := p.Kl_pos.ne'
  have hGm := G0w_mul p
  funext i
  rcases i with k | k <;> fin_cases k <;>
    simp only [field_inl, field_inr, completeInfectionEquilibrium_inl,
      completeInfectionEquilibrium_inr, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.zero_apply, mul_zero,
      add_zero, zero_add, sub_self, hvw]
  all_goals
    set L := p.Kl * (1 - 1 / G0w p) with hL
    clear_value L
  · field_simp; ring
  · have h1 : 1 - L / p.Kl = 1 / G0w p := by rw [hL]; field_simp; ring
    rw [h1]
    field_simp
    linear_combination (-L) * hGm - (L * p.δ * p.φw * p.bf * p.ψ) * hvw
  · field_simp; ring
  · field_simp; ring
  · simp

theorem eq_completeInfectionEquilibrium {x : Fin 4 ⊕ Fin 4 → ℝ}
    (hx : field p x = 0) (hu : ∀ k, x (.inr k) = 0) (h0 : x ≠ 0) :
    x = completeInfectionEquilibrium p := by
  have hG := (G0w_pos p).ne'
  have := p.δ_pos; have := p.μew_pos; have := p.μfw_pos; have := p.μmw_pos; have := p.ψ_pos
  have := p.μl_pos; have := p.bm_pos; have := p.bf_pos; have := p.φw_pos; have := p.vw_pos
  have hK := p.Kl_pos.ne'
  have hGm := G0w_mul p
  have e : ∀ k, field p x (.inl k) = 0 := fun k => congrFun hx (.inl k)
  have e0 := e 0; have e1 := e 1; have e2 := e 2; have e3 := e 3
  simp only [field_inl, hu, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    add_zero] at e0 e1 e2 e3
  have hM : x (.inl 3) = p.bm * p.ψ * x (.inl 1) / p.μmw := by field_simp; linarith
  have hF : x (.inl 2) = p.bf * p.ψ * x (.inl 1) / p.μfw := by field_simp; linarith
  have hE : x (.inl 0) = p.vw * p.φw * x (.inl 2) / (p.δ + p.μew) := by field_simp; linarith
  by_cases hL : x (.inl 1) = 0
  · exfalso
    apply h0
    funext i
    rcases i with k | k
    · fin_cases k
      · simp [hE, hF, hL]
      · exact hL
      · simp [hF, hL]
      · simp [hM, hL]
    · exact hu k
  · rw [hE, hF] at e1
    have hL' : x (.inl 1) = p.Kl * (1 - 1 / G0w p) := by
      have key : (G0w p * (p.Kl - x (.inl 1)) - p.Kl) * x (.inl 1) = 0 := by
        field_simp at e1
        have hP : p.μfw * (p.δ + p.μew) * (p.ψ + p.μl) ≠ 0 := by positivity
        refine (mul_eq_zero.mp ?_).resolve_left hP
        linear_combination e1 + (x (.inl 1) * (p.Kl - x (.inl 1))) * hGm
      rcases mul_eq_zero.mp key with h | h
      · field_simp; linarith
      · exact absurd h hL
    funext i
    rcases i with k | k
    · fin_cases k <;>
        simp only [completeInfectionEquilibrium_inl, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      · rw [hE, hF, hL']
      · exact hL'
      · rw [hF, hL']
      · rw [hM, hL']
    · rw [hu k, completeInfectionEquilibrium_inr]

theorem completeInfectionEquilibrium_nonneg_iff :
    ((∀ i, 0 ≤ completeInfectionEquilibrium p i) ∧ completeInfectionEquilibrium p ≠ 0) ↔
      1 < G0w p := by
  have hG := G0w_pos p
  have := p.δ_pos; have := p.μew_pos; have := p.μfw_pos; have := p.μmw_pos; have := p.ψ_pos
  have := p.bm_pos; have := p.bf_pos; have := p.φw_pos; have := p.vw_pos; have hK := p.Kl_pos
  constructor
  · rintro ⟨hnn, hne⟩
    by_contra hle
    push Not at hle
    have hL : p.Kl * (1 - 1 / G0w p) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hK.le (by rw [sub_nonpos, le_div_iff₀ hG]; linarith)
    have hL0 : p.Kl * (1 - 1 / G0w p) = 0 := le_antisymm hL (by
      simpa [completeInfectionEquilibrium_inl] using hnn (.inl 1))
    apply hne
    funext i
    rcases i with k | k
    · fin_cases k <;>
        simp only [completeInfectionEquilibrium_inl, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.zero_apply, hL0,
          mul_zero, zero_div]
    · exact completeInfectionEquilibrium_inr p k
  · intro h1
    have hL : 0 < p.Kl * (1 - 1 / G0w p) :=
      mul_pos hK (by rw [sub_pos, div_lt_one hG]; exact h1)
    refine ⟨fun i => ?_, fun h => ?_⟩
    · rcases i with k | k
      · fin_cases k <;>
          simp only [completeInfectionEquilibrium_inl, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> positivity
      · rw [completeInfectionEquilibrium_inr]
    · have := congrFun h (.inl 1)
      simp only [completeInfectionEquilibrium_inl, Matrix.cons_val_one, Matrix.cons_val_zero,
        Pi.zero_apply] at this
      linarith

theorem eq_zero_of_maternal_lt_one (hvw : p.vw < 1) {x : Fin 4 ⊕ Fin 4 → ℝ}
    (hx : field p x = 0) (hu : ∀ k, x (.inr k) = 0) : x = 0 := by
  have := p.δ_pos; have := p.μfw_pos; have := p.μmw_pos; have := p.ψ_pos; have := p.μl_pos
  have := p.bm_pos; have := p.bf_pos; have := p.φw_pos; have hK := p.Kl_pos.ne'
  have eu := congrFun hx (.inr 0)
  have e1 := congrFun hx (.inl 1); have e2 := congrFun hx (.inl 2)
  have e3 := congrFun hx (.inl 3)
  simp only [field_inl, field_inr, hu, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, mul_zero, add_zero, zero_add, zero_div, sub_zero,
    Pi.zero_apply] at eu e1 e2 e3
  have hF : x (.inl 2) = 0 := by
    rcases mul_eq_zero.mp eu with h | h
    · exfalso
      rcases mul_eq_zero.mp h with h' | h'
      · linarith
      · linarith
    · exact h
  have hL : x (.inl 1) = 0 := by
    rw [hF, mul_zero, sub_zero] at e2
    rcases mul_eq_zero.mp e2 with h | h
    · exfalso; rcases mul_eq_zero.mp h with h' | h' <;> linarith
    · exact h
  have hM : x (.inl 3) = 0 := by
    rw [hL, mul_zero, zero_sub, neg_eq_zero] at e3
    rcases mul_eq_zero.mp e3 with h | h
    · linarith
    · exact h
  have hE : x (.inl 0) = 0 := by
    rw [hL, zero_div, sub_zero, mul_one, mul_zero, sub_zero] at e1
    rcases mul_eq_zero.mp e1 with h | h
    · linarith
    · exact h
  funext i
  rcases i with k | k
  · fin_cases k
    · exact hE
    · exact hL
    · exact hF
    · exact hM
  · exact hu k

/-! ### The next-generation matrix at the infection-free equilibrium -/

/-- **New-infection matrix of the stage-structured Wolbachia model.** For the egg-laying rate
$\phi_w$ of infected females and the maternal transmission fraction $v_w$, this is the matrix $F$
of new infections in the infected compartments $(E_w, L_w, F_w, M_w)$ at the infection-free
equilibrium: its only nonzero entry, in the row of $E_w$ and the column of $F_w$, is $v_w \phi_w$,
the rate at which infected females lay infected eggs. Indexing the infected compartments
$E_w, L_w, F_w, M_w$ by $0, 1, 2, 3$ is introduced here.

Source: as defined on the repository page
[Next-generation numbers and bistability in a stage-structured Wolbachia model](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/population-dynamics/lotka-volterra-predator-prey-model/stage-structured-wolbachia-invasion-model/next-generation-numbers-and-bistability-in-a-stage-structured-wolbachia-model.md),
which credits [D. Florez, A. J. Young, K. J. Bernabé, J. M. Hyman and Z. Qu, *Modeling Sustained
Transmission of Wolbachia among Anopheles Mosquitoes: Implications for Malaria Control in Haiti*
($\mathcal R_0$ (Section 2.2.2))][florez2023modeling] (not read; unverified). -/
noncomputable def newInfections : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, p.vw * p.φw, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]

/-- **Transition matrix of the stage-structured Wolbachia model.** For the rates of the model
(female and male fractions $b_f, b_m$, emergence rate $\psi$, hatching rate $\delta$, death rates
$\mu_{ew}$ of infected eggs, $\mu_l$ of larvae and pupae, $\mu_{fw}$ of infected females and
$\mu_{mw}$ of infected males), let $G_0^u$ be the next-generation number of uninfected mosquitoes.
This is the matrix $V$ of transitions out of and between the infected compartments
$(E_w, L_w, F_w, M_w)$ at the infection-free equilibrium, where the larval crowding factor is
$1/G_0^u$:

$$
V = \begin{pmatrix} \delta + \mu_{ew} & 0 & 0 & 0 \\ -\delta / G_0^u & \psi + \mu_l & 0 & 0 \\
0 & -b_f \psi & \mu_{fw} & 0 \\ 0 & -b_m \psi & 0 & \mu_{mw} \end{pmatrix}.
$$

Indexing the infected compartments $E_w, L_w, F_w, M_w$ by $0, 1, 2, 3$ is introduced here.

Source: as defined on the repository page
[Next-generation numbers and bistability in a stage-structured Wolbachia model](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/population-dynamics/lotka-volterra-predator-prey-model/stage-structured-wolbachia-invasion-model/next-generation-numbers-and-bistability-in-a-stage-structured-wolbachia-model.md),
which credits [D. Florez, A. J. Young, K. J. Bernabé, J. M. Hyman and Z. Qu, *Modeling Sustained
Transmission of Wolbachia among Anopheles Mosquitoes: Implications for Malaria Control in Haiti*
($\mathcal R_0$ (Section 2.2.2))][florez2023modeling] (not read; unverified). -/
noncomputable def transitions : Matrix (Fin 4) (Fin 4) ℝ :=
  !![p.δ + p.μew, 0, 0, 0; -(p.δ / G0u p), p.ψ + p.μl, 0, 0;
    0, -(p.bf * p.ψ), p.μfw, 0; 0, -(p.bm * p.ψ), 0, p.μmw]

theorem newInfections_eq :
    newInfections p = !![0, 0, p.vw * p.φw, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] := by
  rw [newInfections]

theorem transitions_eq :
    transitions p = !![p.δ + p.μew, 0, 0, 0; -(p.δ / G0u p), p.ψ + p.μl, 0, 0;
      0, -(p.bf * p.ψ), p.μfw, 0; 0, -(p.bm * p.ψ), 0, p.μmw] := by
  rw [transitions]

theorem newInfections_nonneg (i j : Fin 4) : 0 ≤ newInfections p i j := by
  have h := (mul_pos p.vw_pos p.φw_pos).le
  rw [newInfections_eq]
  fin_cases i <;> fin_cases j <;> simp [h]

theorem transitions_isNonsingularMMatrix : (transitions p).IsNonsingularMMatrix := by
  have hG := G0u_pos p
  have := p.δ_pos; have := p.μew_pos; have := p.μl_pos; have := p.ψ_pos; have := p.μfw_pos
  have := p.μmw_pos; have := p.bf_pos; have := p.bm_pos
  have hδG : 0 ≤ p.δ / G0u p := (div_pos p.δ_pos hG).le
  have hbf : 0 ≤ p.bf * p.ψ := by positivity
  have hbm : 0 ≤ p.bm * p.ψ := by positivity
  refine ⟨fun i j hij => ?_, ?_⟩
  · rw [transitions_eq]
    fin_cases i <;> fin_cases j <;> simp [hδG, hbf, hbm] at hij ⊢
  · refine (IsLowerTriangular.isHurwitz_iff (fun i j hij => ?_)).2 (fun i => ?_)
    · rw [OrderDual.toDual_lt_toDual] at hij
      rw [transitions_eq]
      fin_cases i <;> fin_cases j <;> simp_all
    · rw [transitions_eq]
      fin_cases i <;> simp <;> linarith

-- `R₀` of a next-generation matrix whose rows other than the first vanish is its corner entry:
-- the matrix is upper triangular with eigenvalues that entry and `0`. Main computes `R₀` in
-- closed form only for scalar matrices (`R0_smul_one`), so this case is computed here from main's
-- `Matrix.IsUpperTriangular.mem_spectrum_iff`.
private theorem R0_eq_of_row_eq_zero (F V : Matrix (Fin 4) (Fin 4) ℝ)
    (h : ∀ i j, i ≠ 0 → (F * V⁻¹) i j = 0) (h0 : 0 ≤ (F * V⁻¹) 0 0) :
    R0 F V = (F * V⁻¹) 0 0 := by
  set K := (F * V⁻¹).map (algebraMap ℝ ℂ) with hK
  have hKi : ∀ i j, i ≠ 0 → K i j = 0 := fun i j hi => by simp [hK, h i j hi]
  have htri : K.IsUpperTriangular := fun i j hij => hKi i j (by
    intro h0; rw [h0] at hij; exact absurd hij (Fin.not_lt_zero j))
  have hspec : spectrum ℂ K = {((F * V⁻¹) 0 0 : ℂ), 0} := by
    ext μ
    rw [htri.mem_spectrum_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, hi⟩
      by_cases hi0 : i = 0
      · left; rw [← hi, hi0]; simp [hK]
      · right; rw [← hi, hKi i i hi0]
    · rintro (h1 | h1)
      · exact ⟨0, by rw [h1]; simp [hK]⟩
      · exact ⟨1, by rw [h1, hKi 1 1 (by decide)]⟩
  rw [R0, ← hK, spectralRadius, quasispectrum_eq_spectrum_union_zero, hspec,
    Set.union_singleton, Set.insert_eq_of_mem (by simp), iSup_insert, iSup_singleton]
  simp [abs_of_nonneg h0]

theorem R0_eq : R0 (newInfections p) (transitions p) = G0w p / G0u p := by
  have hG := G0u_pos p
  have := p.δ_pos; have := p.μew_pos; have := p.μl_pos; have := p.ψ_pos; have := p.μfw_pos
  have := p.μmw_pos; have := p.bf_pos; have := p.vw_pos; have := p.φw_pos
  have hGne := hG.ne'
  set W : Matrix (Fin 4) (Fin 4) ℝ :=
    !![1 / (p.δ + p.μew), 0, 0, 0;
      p.δ / G0u p / ((p.ψ + p.μl) * (p.δ + p.μew)), 1 / (p.ψ + p.μl), 0, 0;
      p.bf * p.ψ * (p.δ / G0u p) / (p.μfw * (p.ψ + p.μl) * (p.δ + p.μew)),
        p.bf * p.ψ / (p.μfw * (p.ψ + p.μl)), 1 / p.μfw, 0;
      p.bm * p.ψ * (p.δ / G0u p) / (p.μmw * (p.ψ + p.μl) * (p.δ + p.μew)),
        p.bm * p.ψ / (p.μmw * (p.ψ + p.μl)), 0, 1 / p.μmw] with hW
  have hinv : (transitions p)⁻¹ = W := by
    refine inv_eq_right_inv ?_
    rw [transitions_eq, hW]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> ring
  have hFW0 : ∀ j, (newInfections p * W) 0 j = p.vw * p.φw * W 2 j := by
    intro j
    rw [Matrix.mul_apply, Fin.sum_univ_four, newInfections_eq]
    simp
  have hFWi : ∀ i j, i ≠ 0 → (newInfections p * W) i j = 0 := by
    intro i j hi
    rw [Matrix.mul_apply, Fin.sum_univ_four, newInfections_eq]
    fin_cases i
    · exact absurd rfl hi
    all_goals simp
  have hW20 : W 2 0 =
      p.bf * p.ψ * (p.δ / G0u p) / (p.μfw * (p.ψ + p.μl) * (p.δ + p.μew)) := by
    rw [hW]; simp
  have hpos : 0 ≤ p.vw * p.φw * W 2 0 := by rw [hW20]; positivity
  rw [R0_eq_of_row_eq_zero _ _ (fun i j hi => by rw [hinv, hFWi i j hi])
    (by rw [hinv, hFW0]; exact hpos), hinv, hFW0, hW20, G0w_eq, G0u_eq]
  field_simp

theorem G0w_div_G0u :
    G0w p / G0u p = p.vw * p.μfu * p.φw * (p.δ + p.μeu) / (p.μfw * p.φu * (p.δ + p.μew)) := by
  have := p.δ_pos; have := p.μew_pos; have := p.μeu_pos; have := p.μl_pos; have := p.ψ_pos
  have := p.μfw_pos; have := p.μfu_pos; have := p.bf_pos; have := p.φu_pos
  rw [G0w_eq, G0u_eq]
  field_simp

end Domains.Biology.PopulationDynamics.StageStructuredWolbachia

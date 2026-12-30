/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# Vector Allee effect in a mating and blood-meal mosquito model

* `Domains.Biology.Ecology.VectorAllee.Params`,
  `Domains.Biology.Ecology.VectorAllee.reducedField`,
  `Domains.Biology.Ecology.VectorAllee.fullField`,
  `Domains.Biology.Ecology.VectorAllee.omegaSet` and
  `Domains.Biology.Ecology.VectorAllee.equilibrium`: the positive parameters (with $\omega < 1$)
  of the mating and blood-meal mosquito model, its reduced model on $\mathbb R^7$ and full model on
  $\mathbb R^8$ with $\varepsilon > 0$, the state set $\Omega$, and the state $\mathbf x^*(A)$ with
  aquatic level $A \ge 0$, for $\mathcal R < 1$.
* `Domains.Biology.Ecology.VectorAllee.Params.alpha`,
  `Domains.Biology.Ecology.VectorAllee.Params.R`,
  `Domains.Biology.Ecology.VectorAllee.Params.rhoD`,
  `Domains.Biology.Ecology.VectorAllee.Params.Gamma`,
  `Domains.Biology.Ecology.VectorAllee.Params.Delta` and
  `Domains.Biology.Ecology.VectorAllee.Params.Nstar`: the mating coefficient $\alpha$, the mean
  number $\mathcal R$ of returning reproductive cycles, the recruitment threshold parameter
  $\rho \mathcal D$ (for $\mathcal R < 1$), the scaled losses $\Gamma$ and $\Delta$ and the Allee
  threshold $N^*$.
* `Domains.Biology.Ecology.VectorAllee.reducedField_cooperative`: the reduced model is cooperative
  on $\Omega$.
* `Domains.Biology.Ecology.VectorAllee.equilibria`: for $\mathcal R < 1$, the nonzero equilibria in
  $\Omega$ are the states $\mathbf x^*(A)$ with $A \in (0, L_P)$ a root of the equilibrium
  quadratic.
* `Domains.Biology.Ecology.VectorAllee.equilibria_count`: for $\mathcal R < 1$, there are zero, one
  or two positive equilibria in $\Omega$ as $\rho \mathcal D <$, $=$ or $> N^*$, ordered as
  $\mathbf 0 \ll \mathbf x^*(A_1) \ll \mathbf x^*(A_2)$ in the last case.
* `Domains.Biology.Ecology.VectorAllee.roots_monotone`: as $\rho \mathcal D$ increases from $N^*$
  to $\infty$, the smaller root decreases to $0$ and the larger increases to $L_P$.
-/

public section

namespace Domains.Biology.Ecology.VectorAllee

open Filter Topology

/-- **Parameters of the mating and blood-meal mosquito model.** The model has aquatic biomass
$A$, newly emerged males $M_B$ and females $F_B$, mated females $B$, females questing for blood on
humans ($Q_H$) or other vertebrates ($Q_V$) and fed females ($R_H$, $R_V$). Its parameters are the
oviposition rate $\lambda_0$, the aquatic carrying capacity $L_P$, the emergence rate $\gamma$, the
aquatic death rates $\mu_{A1}$ and $\mu_{A2}$, the biomass-to-individual conversion $\xi$, the
female fraction $\theta$, the male death rate $\mu_{M_B}$, the mating rate $S$, the death rate
$\mu_{F_B}$ of emerged females, the questing rate $b$, the death rate $\mu_B$ of mated females,
the fraction $\omega$ of questing females seeking humans, the host-encounter rates $\tau_H$ and
$\tau_V$ with host densities $H$ and $V$, the questing death rates $\mu_{Q_H}$ and $\mu_{Q_V}$,
the feeding success probabilities $p$ and $q$, the return rates $a_H$ and $a_V$ and the death rates
$\mu_{R_H}$ and $\mu_{R_V}$ of fed females. All are positive and $\omega < 1$; the page leaves these
ranges implicit, and they are the reading introduced here.

Source: as defined on the repository page [Vector Allee effect in a mating and blood-meal mosquito model](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/population-dynamics/evolutionary-games-graphs-and-within-host-models/ecological-stochastic-and-evolutionary-models/ecological-interaction-models/allee-dynamics-in-gonotrophic-cycle-mosquito-models/vector-allee-effect-in-a-mating-and-blood-meal-mosquito-model.md),
which credits [J. Banasiak, Bime M. Ghakanyuy and Gideon A. Ngwa, *A vector Allee effect in
mosquito dynamics* (numbering as in arXiv:2411.06551: Section 2.1, Lemma 3.1, Theorems 3.1–3.4,
Corollary 3.1 and Theorem 4.1)][banasiak2025vector] (not read; unverified). -/
structure Params where
  /-- The oviposition rate $\lambda_0$. -/
  lam0 : ℝ
  /-- The aquatic carrying capacity $L_P$. -/
  LP : ℝ
  /-- The emergence rate $\gamma$. -/
  gam : ℝ
  /-- The linear aquatic death rate $\mu_{A1}$. -/
  muA1 : ℝ
  /-- The density-dependent aquatic death rate $\mu_{A2}$. -/
  muA2 : ℝ
  /-- The biomass-to-individual conversion $\xi$. -/
  xi : ℝ
  /-- The female fraction $\theta$. -/
  theta : ℝ
  /-- The male death rate $\mu_{M_B}$. -/
  muMB : ℝ
  /-- The mating rate $S$. -/
  S : ℝ
  /-- The death rate of emerged females $\mu_{F_B}$. -/
  muFB : ℝ
  /-- The questing rate $b$. -/
  b : ℝ
  /-- The death rate of mated females $\mu_B$. -/
  muB : ℝ
  /-- The fraction questing on humans $\omega$. -/
  omega : ℝ
  /-- The human-encounter rate $\tau_H$. -/
  tauH : ℝ
  /-- The human density $H$. -/
  H : ℝ
  /-- The death rate questing on humans $\mu_{Q_H}$. -/
  muQH : ℝ
  /-- The vertebrate-encounter rate $\tau_V$. -/
  tauV : ℝ
  /-- The vertebrate density $V$. -/
  V : ℝ
  /-- The death rate questing on vertebrates $\mu_{Q_V}$. -/
  muQV : ℝ
  /-- The feeding success on humans $p$. -/
  p : ℝ
  /-- The return rate after a human blood meal $a_H$. -/
  aH : ℝ
  /-- The death rate after a human blood meal $\mu_{R_H}$. -/
  muRH : ℝ
  /-- The feeding success on vertebrates $q$. -/
  q : ℝ
  /-- The return rate after a vertebrate blood meal $a_V$. -/
  aV : ℝ
  /-- The death rate after a vertebrate blood meal $\mu_{R_V}$. -/
  muRV : ℝ
  lam0_pos : 0 < lam0
  LP_pos : 0 < LP
  gam_pos : 0 < gam
  muA1_pos : 0 < muA1
  muA2_pos : 0 < muA2
  xi_pos : 0 < xi
  theta_pos : 0 < theta
  muMB_pos : 0 < muMB
  S_pos : 0 < S
  muFB_pos : 0 < muFB
  b_pos : 0 < b
  muB_pos : 0 < muB
  omega_pos : 0 < omega
  omega_lt_one : omega < 1
  tauH_pos : 0 < tauH
  H_pos : 0 < H
  muQH_pos : 0 < muQH
  tauV_pos : 0 < tauV
  V_pos : 0 < V
  muQV_pos : 0 < muQV
  p_pos : 0 < p
  aH_pos : 0 < aH
  muRH_pos : 0 < muRH
  q_pos : 0 < q
  aV_pos : 0 < aV
  muRV_pos : 0 < muRV

namespace Params

variable (P : Params)

/-- **Mating coefficient.** For the parameters of the mosquito model, with mating rate $S$,
conversion $\xi$, emergence rate $\gamma$ and male death rate $\mu_{M_B}$, the mating coefficient of
the reduced model is $\alpha = S \xi \gamma / \mu_{M_B}$, positive.

Source: as defined on the repository page [Vector Allee effect in a mating and blood-meal mosquito model](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/population-dynamics/evolutionary-games-graphs-and-within-host-models/ecological-stochastic-and-evolutionary-models/ecological-interaction-models/allee-dynamics-in-gonotrophic-cycle-mosquito-models/vector-allee-effect-in-a-mating-and-blood-meal-mosquito-model.md),
which credits [J. Banasiak, Bime M. Ghakanyuy and Gideon A. Ngwa, *A vector Allee effect in
mosquito dynamics* (numbering as in arXiv:2411.06551: Section 2.1, Lemma 3.1, Theorems 3.1–3.4,
Corollary 3.1 and Theorem 4.1)][banasiak2025vector] (not read; unverified). -/
noncomputable def alpha : ℝ := P.S * P.xi * P.gam / P.muMB

/-- **Mean number of returning reproductive cycles.** For the parameters of the mosquito model,

$$\mathcal R = \frac{b}{b + \mu_B} \Big( \frac{(1 - \omega) q a_V}{a_V + \mu_{R_V}}
  \frac{\tau_V V}{\tau_V V + \mu_{Q_V}} + \frac{\omega p a_H}{a_H + \mu_{R_H}}
  \frac{\tau_H H}{\tau_H H + \mu_{Q_H}} \Big),$$

the mean number of returning reproductive cycles of a breeding female; it is positive.

Source: as defined on the repository page [Vector Allee effect in a mating and blood-meal mosquito model](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/population-dynamics/evolutionary-games-graphs-and-within-host-models/ecological-stochastic-and-evolutionary-models/ecological-interaction-models/allee-dynamics-in-gonotrophic-cycle-mosquito-models/vector-allee-effect-in-a-mating-and-blood-meal-mosquito-model.md),
which credits [J. Banasiak, Bime M. Ghakanyuy and Gideon A. Ngwa, *A vector Allee effect in
mosquito dynamics* (numbering as in arXiv:2411.06551: Section 2.1, Lemma 3.1, Theorems 3.1–3.4,
Corollary 3.1 and Theorem 4.1)][banasiak2025vector] (not read; unverified). -/
noncomputable def R : ℝ :=
  P.b / (P.b + P.muB) *
    ((1 - P.omega) * P.q * P.aV / (P.aV + P.muRV) * (P.tauV * P.V / (P.tauV * P.V + P.muQV)) +
      P.omega * P.p * P.aH / (P.aH + P.muRH) * (P.tauH * P.H / (P.tauH * P.H + P.muQH)))

/-- **Recruitment threshold parameter.** For the parameters of the mosquito model with
$\mathcal R < 1$, where $\mathcal R$ is the mean number of returning reproductive cycles,

$$\rho \mathcal D = \frac{\lambda_0 \theta \xi \gamma}{\mu_{A2}}
  \frac{\mathcal R}{1 - \mathcal R},$$

positive.

Source: as defined on the repository page [Vector Allee effect in a mating and blood-meal mosquito model](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/population-dynamics/evolutionary-games-graphs-and-within-host-models/ecological-stochastic-and-evolutionary-models/ecological-interaction-models/allee-dynamics-in-gonotrophic-cycle-mosquito-models/vector-allee-effect-in-a-mating-and-blood-meal-mosquito-model.md),
which credits [J. Banasiak, Bime M. Ghakanyuy and Gideon A. Ngwa, *A vector Allee effect in
mosquito dynamics* (numbering as in arXiv:2411.06551: Section 2.1, Lemma 3.1, Theorems 3.1–3.4,
Corollary 3.1 and Theorem 4.1)][banasiak2025vector] (not read; unverified). -/
@[nolint unusedArguments]
noncomputable def rhoD (_hR : P.R < 1) : ℝ :=
  P.lam0 * P.theta * P.xi * P.gam / P.muA2 * (P.R / (1 - P.R))

/-- **Scaled aquatic loss.** For the parameters of the mosquito model,
$\Gamma = (\gamma + \mu_{A1}) / \mu_{A2}$, positive.

Source: as defined on the repository page [Vector Allee effect in a mating and blood-meal mosquito model](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/population-dynamics/evolutionary-games-graphs-and-within-host-models/ecological-stochastic-and-evolutionary-models/ecological-interaction-models/allee-dynamics-in-gonotrophic-cycle-mosquito-models/vector-allee-effect-in-a-mating-and-blood-meal-mosquito-model.md),
which credits [J. Banasiak, Bime M. Ghakanyuy and Gideon A. Ngwa, *A vector Allee effect in
mosquito dynamics* (numbering as in arXiv:2411.06551: Section 2.1, Lemma 3.1, Theorems 3.1–3.4,
Corollary 3.1 and Theorem 4.1)][banasiak2025vector] (not read; unverified). -/
noncomputable def Gamma : ℝ := (P.gam + P.muA1) / P.muA2

/-- **Scaled female loss.** For the parameters of the mosquito model,
$\Delta = \mu_{F_B} / \alpha$ with $\alpha = S \xi \gamma / \mu_{M_B}$ the mating coefficient,
positive.

Source: as defined on the repository page [Vector Allee effect in a mating and blood-meal mosquito model](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/population-dynamics/evolutionary-games-graphs-and-within-host-models/ecological-stochastic-and-evolutionary-models/ecological-interaction-models/allee-dynamics-in-gonotrophic-cycle-mosquito-models/vector-allee-effect-in-a-mating-and-blood-meal-mosquito-model.md),
which credits [J. Banasiak, Bime M. Ghakanyuy and Gideon A. Ngwa, *A vector Allee effect in
mosquito dynamics* (numbering as in arXiv:2411.06551: Section 2.1, Lemma 3.1, Theorems 3.1–3.4,
Corollary 3.1 and Theorem 4.1)][banasiak2025vector] (not read; unverified). -/
noncomputable def Delta : ℝ := P.muFB / P.alpha

/-- **Allee threshold.** For the parameters of the mosquito model, with $\Gamma$ and $\Delta$ the
scaled aquatic and female losses and $l = 1 / L_P$,

$$N^* = \Gamma + \Delta + 2 l \Gamma \Delta +
  2 \sqrt{\Gamma \Delta + l (\Gamma + \Delta) \Gamma \Delta + l^2 \Gamma^2 \Delta^2},$$

the larger root of the discriminant $(\Gamma + \Delta - x)^2 - 4 (l x + 1) \Gamma \Delta$ of the
equilibrium quadratic, as a function of $x = \rho \mathcal D$.

Source: as defined on the repository page [Vector Allee effect in a mating and blood-meal mosquito model](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/population-dynamics/evolutionary-games-graphs-and-within-host-models/ecological-stochastic-and-evolutionary-models/ecological-interaction-models/allee-dynamics-in-gonotrophic-cycle-mosquito-models/vector-allee-effect-in-a-mating-and-blood-meal-mosquito-model.md),
which credits [J. Banasiak, Bime M. Ghakanyuy and Gideon A. Ngwa, *A vector Allee effect in
mosquito dynamics* (numbering as in arXiv:2411.06551: Section 2.1, Lemma 3.1, Theorems 3.1–3.4,
Corollary 3.1 and Theorem 4.1)][banasiak2025vector] (not read; unverified). -/
noncomputable def Nstar : ℝ :=
  P.Gamma + P.Delta + 2 * (1 / P.LP) * P.Gamma * P.Delta +
    2 * Real.sqrt (P.Gamma * P.Delta + 1 / P.LP * (P.Gamma + P.Delta) * P.Gamma * P.Delta +
      (1 / P.LP) ^ 2 * P.Gamma ^ 2 * P.Delta ^ 2)

end Params

/-- **Reduced mosquito model.** For the parameters of the mosquito model, setting $\varepsilon = 0$
in the full model gives the quasi-steady state $M_B = \xi \gamma A / \mu_{M_B}$ and the reduced
system on states $(A, F_B, B, Q_H, Q_V, R_H, R_V) \in \mathbb R^7$ (in this order), with mating
coefficient $\alpha = S \xi \gamma / \mu_{M_B}$:

$$\begin{aligned}
A' &= \lambda_0 (a_H R_H + a_V R_V) \Big( 1 - \frac{A}{L_P} \Big) -
  (\gamma + \mu_{A1} + \mu_{A2} A) A, \qquad F_B' = \theta \xi \gamma A - \alpha A F_B -
  \mu_{F_B} F_B,\\
B' &= \alpha A F_B + a_H R_H + a_V R_V - (b + \mu_B) B, \qquad
  Q_H' = b \omega B - (\tau_H H + \mu_{Q_H}) Q_H,\\
Q_V' &= b (1 - \omega) B - (\tau_V V + \mu_{Q_V}) Q_V, \qquad
  R_H' = p \tau_H H Q_H - (a_H + \mu_{R_H}) R_H,\\
R_V' &= q \tau_V V Q_V - (a_V + \mu_{R_V}) R_V.
\end{aligned}$$

Source: as defined on the repository page [Vector Allee effect in a mating and blood-meal mosquito model](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/population-dynamics/evolutionary-games-graphs-and-within-host-models/ecological-stochastic-and-evolutionary-models/ecological-interaction-models/allee-dynamics-in-gonotrophic-cycle-mosquito-models/vector-allee-effect-in-a-mating-and-blood-meal-mosquito-model.md),
which credits [J. Banasiak, Bime M. Ghakanyuy and Gideon A. Ngwa, *A vector Allee effect in
mosquito dynamics* (numbering as in arXiv:2411.06551: Section 2.1, Lemma 3.1, Theorems 3.1–3.4,
Corollary 3.1 and Theorem 4.1)][banasiak2025vector] (not read; unverified). -/
noncomputable def reducedField (P : Params) (x : Fin 7 → ℝ) : Fin 7 → ℝ :=
  ![P.lam0 * (P.aH * x 5 + P.aV * x 6) * (1 - x 0 / P.LP) - (P.gam + P.muA1 + P.muA2 * x 0) * x 0,
    P.theta * P.xi * P.gam * x 0 - P.alpha * x 0 * x 1 - P.muFB * x 1,
    P.alpha * x 0 * x 1 + P.aH * x 5 + P.aV * x 6 - (P.b + P.muB) * x 2,
    P.b * P.omega * x 2 - (P.tauH * P.H + P.muQH) * x 3,
    P.b * (1 - P.omega) * x 2 - (P.tauV * P.V + P.muQV) * x 4,
    P.p * P.tauH * P.H * x 3 - (P.aH + P.muRH) * x 5,
    P.q * P.tauV * P.V * x 4 - (P.aV + P.muRV) * x 6]

/-- **Full mosquito model.** For the parameters of the mosquito model and a small parameter
$\varepsilon > 0$, the full system on states $(A, M_B, F_B, B, Q_H, Q_V, R_H, R_V) \in \mathbb R^8$
(in this order) is

$$\begin{aligned}
A' &= \lambda_0 (a_H R_H + a_V R_V) \Big( 1 - \frac{A}{L_P} \Big) -
  (\gamma + \mu_{A1} + \mu_{A2} A) A,\\
\varepsilon M_B' &= (1 - \varepsilon \theta) \xi \gamma A - \mu_{M_B} M_B, \qquad
  F_B' = \theta \xi \gamma A - S M_B F_B - \mu_{F_B} F_B,\\
B' &= S M_B F_B + a_H R_H + a_V R_V - (b + \mu_B) B, \qquad
  Q_H' = b \omega B - (\tau_H H + \mu_{Q_H}) Q_H,\\
Q_V' &= b (1 - \omega) B - (\tau_V V + \mu_{Q_V}) Q_V, \qquad
  R_H' = p \tau_H H Q_H - (a_H + \mu_{R_H}) R_H,\\
R_V' &= q \tau_V V Q_V - (a_V + \mu_{R_V}) R_V,
\end{aligned}$$

written with $M_B' = ((1 - \varepsilon \theta) \xi \gamma A - \mu_{M_B} M_B) / \varepsilon$.

Source: as defined on the repository page [Vector Allee effect in a mating and blood-meal mosquito model](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/population-dynamics/evolutionary-games-graphs-and-within-host-models/ecological-stochastic-and-evolutionary-models/ecological-interaction-models/allee-dynamics-in-gonotrophic-cycle-mosquito-models/vector-allee-effect-in-a-mating-and-blood-meal-mosquito-model.md),
which credits [J. Banasiak, Bime M. Ghakanyuy and Gideon A. Ngwa, *A vector Allee effect in
mosquito dynamics* (numbering as in arXiv:2411.06551: Section 2.1, Lemma 3.1, Theorems 3.1–3.4,
Corollary 3.1 and Theorem 4.1)][banasiak2025vector] (not read; unverified). -/
@[nolint unusedArguments]
noncomputable def fullField (P : Params) (ε : ℝ) (_hε : 0 < ε) (x : Fin 8 → ℝ) : Fin 8 → ℝ :=
  ![P.lam0 * (P.aH * x 6 + P.aV * x 7) * (1 - x 0 / P.LP) - (P.gam + P.muA1 + P.muA2 * x 0) * x 0,
    ((1 - ε * P.theta) * P.xi * P.gam * x 0 - P.muMB * x 1) / ε,
    P.theta * P.xi * P.gam * x 0 - P.S * x 1 * x 2 - P.muFB * x 2,
    P.S * x 1 * x 2 + P.aH * x 6 + P.aV * x 7 - (P.b + P.muB) * x 3,
    P.b * P.omega * x 3 - (P.tauH * P.H + P.muQH) * x 4,
    P.b * (1 - P.omega) * x 3 - (P.tauV * P.V + P.muQV) * x 5,
    P.p * P.tauH * P.H * x 4 - (P.aH + P.muRH) * x 6,
    P.q * P.tauV * P.V * x 5 - (P.aV + P.muRV) * x 7]

/-- **The state set $\Omega$.** For the parameters of the mosquito model, $\Omega$ is the set of
states $(A, F_B, B, Q_H, Q_V, R_H, R_V)$ of the reduced model with every coordinate nonnegative,
$A \le L_P$ and $F_B \le \theta \mu_{M_B} / S$. The page lists the bounds on $A$ and $F_B$; the
nonnegativity of the other coordinates, which are population sizes, is the reading introduced here.

Source: as defined on the repository page [Vector Allee effect in a mating and blood-meal mosquito model](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/population-dynamics/evolutionary-games-graphs-and-within-host-models/ecological-stochastic-and-evolutionary-models/ecological-interaction-models/allee-dynamics-in-gonotrophic-cycle-mosquito-models/vector-allee-effect-in-a-mating-and-blood-meal-mosquito-model.md),
which credits [J. Banasiak, Bime M. Ghakanyuy and Gideon A. Ngwa, *A vector Allee effect in
mosquito dynamics* (numbering as in arXiv:2411.06551: Section 2.1, Lemma 3.1, Theorems 3.1–3.4,
Corollary 3.1 and Theorem 4.1)][banasiak2025vector] (not read; unverified). -/
def omegaSet (P : Params) : Set (Fin 7 → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ x 0 ≤ P.LP ∧ x 1 ≤ P.theta * P.muMB / P.S}

/-- **Equilibrium with aquatic level $A$.** For the parameters of the mosquito model with
$\mathcal R < 1$ and an aquatic level $A \ge 0$, the state $\mathbf x^*(A)$ of the reduced model has
$F_B = \theta \xi \gamma A / (\alpha A + \mu_{F_B})$,
$B = \alpha A F_B / ((b + \mu_B)(1 - \mathcal R))$, $Q_H = b \omega B / (\tau_H H + \mu_{Q_H})$,
$Q_V = b (1 - \omega) B / (\tau_V V + \mu_{Q_V})$, $R_H = p \tau_H H Q_H / (a_H + \mu_{R_H})$ and
$R_V = q \tau_V V Q_V / (a_V + \mu_{R_V})$, the values the last six equations of the reduced model
force at equilibrium; $\mathbf x^*(0) = \mathbf 0$.

Source: as defined on the repository page [Vector Allee effect in a mating and blood-meal mosquito model](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/population-dynamics/evolutionary-games-graphs-and-within-host-models/ecological-stochastic-and-evolutionary-models/ecological-interaction-models/allee-dynamics-in-gonotrophic-cycle-mosquito-models/vector-allee-effect-in-a-mating-and-blood-meal-mosquito-model.md),
which credits [J. Banasiak, Bime M. Ghakanyuy and Gideon A. Ngwa, *A vector Allee effect in
mosquito dynamics* (numbering as in arXiv:2411.06551: Section 2.1, Lemma 3.1, Theorems 3.1–3.4,
Corollary 3.1 and Theorem 4.1)][banasiak2025vector] (not read; unverified). -/
@[nolint unusedArguments]
noncomputable def equilibrium (P : Params) (_hR : P.R < 1) (A : ℝ) (_hA : 0 ≤ A) : Fin 7 → ℝ :=
  let F := P.theta * P.xi * P.gam * A / (P.alpha * A + P.muFB)
  let B := P.alpha * A * F / ((P.b + P.muB) * (1 - P.R))
  let QH := P.b * P.omega * B / (P.tauH * P.H + P.muQH)
  let QV := P.b * (1 - P.omega) * B / (P.tauV * P.V + P.muQV)
  ![A, F, B, QH, QV, P.p * P.tauH * P.H * QH / (P.aH + P.muRH),
    P.q * P.tauV * P.V * QV / (P.aV + P.muRV)]

namespace Params

variable (P : Params)

theorem alpha_pos : 0 < P.alpha := by
  unfold alpha
  have := P.S_pos; have := P.xi_pos; have := P.gam_pos; have := P.muMB_pos
  positivity

theorem R_pos : 0 < P.R := by
  unfold R
  have := P.b_pos; have := P.muB_pos; have := P.omega_pos; have := P.omega_lt_one
  have := P.q_pos; have := P.aV_pos; have := P.muRV_pos; have := P.tauV_pos; have := P.V_pos
  have := P.muQV_pos; have := P.p_pos; have := P.aH_pos; have := P.muRH_pos; have := P.tauH_pos
  have := P.H_pos; have := P.muQH_pos
  have h1 : 0 < 1 - P.omega := by linarith
  positivity

theorem rhoD_pos (hR : P.R < 1) : 0 < P.rhoD hR := by
  unfold rhoD
  have := P.lam0_pos; have := P.theta_pos; have := P.xi_pos; have := P.gam_pos
  have := P.muA2_pos; have := P.R_pos
  have h1 : 0 < 1 - P.R := by linarith
  positivity

theorem Gamma_pos : 0 < P.Gamma := by
  unfold Gamma; have := P.gam_pos; have := P.muA1_pos; have := P.muA2_pos; positivity

theorem Delta_pos : 0 < P.Delta := by
  unfold Delta; have := P.muFB_pos; have := P.alpha_pos; positivity

end Params

-- The discriminant of the equilibrium quadratic factors through the Allee threshold.
private theorem disc_eq (Γ Δ l x : ℝ) (hΓ : 0 < Γ) (hΔ : 0 < Δ) (hl : 0 < l) :
    (Γ + Δ - x) ^ 2 - 4 * (l * x + 1) * (Γ * Δ) =
      (x - (Γ + Δ + 2 * l * Γ * Δ + 2 * Real.sqrt (Γ * Δ + l * (Γ + Δ) * Γ * Δ +
        l ^ 2 * Γ ^ 2 * Δ ^ 2))) *
      (x - (Γ + Δ + 2 * l * Γ * Δ - 2 * Real.sqrt (Γ * Δ + l * (Γ + Δ) * Γ * Δ +
        l ^ 2 * Γ ^ 2 * Δ ^ 2))) := by
  have hs := Real.sq_sqrt (show 0 ≤ Γ * Δ + l * (Γ + Δ) * Γ * Δ + l ^ 2 * Γ ^ 2 * Δ ^ 2 by
    positivity)
  linear_combination 4 * hs

-- A positive root of the equilibrium quadratic lies below `1 / l`.
private theorem root_lt (Γ Δ l x A : ℝ) (hΓ : 0 < Γ) (hΔ : 0 < Δ) (hl : 0 < l) (hx : 0 < x)
    (hA : 0 < A) (hq : (l * x + 1) * A ^ 2 + (Γ + Δ - x) * A + Γ * Δ = 0) : A < 1 / l := by
  rw [lt_div_iff₀ hl]
  by_contra h
  push Not at h
  nlinarith [mul_pos hx hA, mul_nonneg (mul_pos hx hA).le (sub_nonneg.2 h), mul_pos hΓ hΔ]

-- Along a coordinate line `x + t e_j`, each other component of the reduced field is affine in `t`.
private theorem affine (P : Params) (x : Fin 7 → ℝ) (i j : Fin 7) (hij : i ≠ j) (t : ℝ) :
    reducedField P (x + t • Pi.single j 1) i =
      reducedField P x i + t * (reducedField P (x + Pi.single j 1) i - reducedField P x i) := by
  fin_cases i <;> fin_cases j <;> simp [reducedField] at hij ⊢ <;> ring

/-- **The reduced model is cooperative on $\Omega$.** For the parameters of the mosquito model, let
$f$ be the field of the reduced model on states $(A, F_B, B, Q_H, Q_V, R_H, R_V) \in \mathbb R^7$
and $\Omega$ the set of nonnegative states with $A \le L_P$ and $F_B \le \theta \mu_{M_B} / S$.
At every state $x \in \Omega$, for coordinates $i \ne j$, the partial derivative of the $i$-th
component of $f$ in the $j$-th coordinate, the derivative of $t \mapsto f_i(x + t e_j)$ at $t = 0$
with $e_j$ the $j$-th unit vector, exists and is nonnegative.

Source: as stated on the repository page [Vector Allee effect in a mating and blood-meal mosquito model](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/population-dynamics/evolutionary-games-graphs-and-within-host-models/ecological-stochastic-and-evolutionary-models/ecological-interaction-models/allee-dynamics-in-gonotrophic-cycle-mosquito-models/vector-allee-effect-in-a-mating-and-blood-meal-mosquito-model.md),
which credits [J. Banasiak, Bime M. Ghakanyuy and Gideon A. Ngwa, *A vector Allee effect in
mosquito dynamics* (numbering as in arXiv:2411.06551: Section 2.1, Lemma 3.1, Theorems 3.1–3.4,
Corollary 3.1 and Theorem 4.1)][banasiak2025vector] (not read; unverified). -/
theorem reducedField_cooperative (P : Params) {x : Fin 7 → ℝ} (hx : x ∈ omegaSet P) {i j : Fin 7}
    (hij : i ≠ j) :
    ∃ c, 0 ≤ c ∧ HasDerivAt (fun t : ℝ => reducedField P (x + t • Pi.single j 1) i) c 0 := by
  obtain ⟨hnn, hA, hF⟩ := hx
  have hal : P.alpha * x 1 ≤ P.theta * P.xi * P.gam := by
    have h := (le_div_iff₀ P.S_pos).1 hF
    rw [Params.alpha, div_mul_eq_mul_div, div_le_iff₀ P.muMB_pos]
    nlinarith [mul_pos P.xi_pos P.gam_pos]
  have h1 : 0 ≤ 1 - x 0 / P.LP := by rw [sub_nonneg, div_le_one P.LP_pos]; exact hA
  have := P.lam0_pos; have := P.aH_pos; have := P.aV_pos; have := P.alpha_pos
  have := P.b_pos; have := P.omega_pos; have := P.omega_lt_one; have := P.p_pos
  have := P.tauH_pos; have := P.H_pos; have := P.q_pos; have := P.tauV_pos; have := P.V_pos
  have h0 := hnn 0; have h1' := hnn 1
  refine ⟨reducedField P (x + Pi.single j 1) i - reducedField P x i, ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [reducedField] at hij ⊢ <;>
      nlinarith [mul_nonneg (mul_pos P.lam0_pos P.aH_pos).le h1,
        mul_nonneg (mul_pos P.lam0_pos P.aV_pos).le h1, mul_nonneg P.alpha_pos.le h0,
        mul_nonneg P.alpha_pos.le h1', mul_pos P.b_pos P.omega_pos,
        mul_pos (mul_pos P.p_pos P.tauH_pos) P.H_pos, mul_pos (mul_pos P.q_pos P.tauV_pos) P.V_pos,
        mul_pos P.b_pos (sub_pos.2 P.omega_lt_one)]
  · have hfun : (fun t : ℝ => reducedField P (x + t • Pi.single j 1) i) =
        fun t => reducedField P x i +
          t * (reducedField P (x + Pi.single j 1) i - reducedField P x i) := by
      funext t
      exact affine P x i j hij t
    rw [hfun]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const
      (reducedField P (x + Pi.single j 1) i - reducedField P x i)).const_add (reducedField P x i)

-- The linear stages of the gonotrophic cycle return `(b + μ_B) 𝓡 B` fed females per unit time.
private theorem sum_fed (P : Params) (B : ℝ) :
    P.aH * (P.p * P.tauH * P.H * (P.b * P.omega * B / (P.tauH * P.H + P.muQH)) /
        (P.aH + P.muRH)) +
      P.aV * (P.q * P.tauV * P.V * (P.b * (1 - P.omega) * B / (P.tauV * P.V + P.muQV)) /
        (P.aV + P.muRV)) = (P.b + P.muB) * P.R * B := by
  have := P.b_pos; have := P.muB_pos; have := P.tauH_pos; have := P.H_pos; have := P.muQH_pos
  have := P.tauV_pos; have := P.V_pos; have := P.muQV_pos; have := P.aH_pos; have := P.muRH_pos
  have := P.aV_pos; have := P.muRV_pos
  unfold Params.R
  field_simp
  ring

-- The aquatic component of the field at `x*(A)` is `-μ_{A2} A / (A + Δ)` times the quadratic.
private theorem field0_equilibrium (P : Params) (hR : P.R < 1) (A : ℝ) (hA : 0 ≤ A) :
    reducedField P (equilibrium P hR A hA) 0 =
      -(P.muA2 * A / (A + P.Delta) * ((1 / P.LP * P.rhoD hR + 1) * A ^ 2 +
        (P.Gamma + P.Delta - P.rhoD hR) * A + P.Gamma * P.Delta)) := by
  have hα := P.alpha_pos; have := P.muFB_pos; have := P.b_pos; have := P.muB_pos
  have := P.LP_pos; have := P.muA2_pos; have hRp := P.R_pos
  have h1R : (1 - P.R) ≠ 0 := by linarith
  have hden : P.alpha * A + P.muFB ≠ 0 := by positivity
  have hsum := sum_fed P (P.alpha * A * (P.theta * P.xi * P.gam * A / (P.alpha * A + P.muFB)) /
    ((P.b + P.muB) * (1 - P.R)))
  simp only [reducedField, equilibrium, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at hsum ⊢
  rw [hsum]
  unfold Params.rhoD Params.Gamma Params.Delta
  have hΔ : A + P.muFB / P.alpha ≠ 0 := by positivity
  field_simp
  ring

-- The nonzero equilibria in `Ω` are the states `x*(A)` with `A` a root in `(0, L_P)`.
private theorem eq_zero_imp (P : Params) (hR : P.R < 1) (x : Fin 7 → ℝ) (hx : x ∈ omegaSet P)
    (hx0 : x ≠ 0) (hfx : reducedField P x = 0) :
    0 < x 0 ∧ x 0 < P.LP ∧
      (1 / P.LP * P.rhoD hR + 1) * x 0 ^ 2 + (P.Gamma + P.Delta - P.rhoD hR) * x 0 +
        P.Gamma * P.Delta = 0 ∧
      ∃ h : 0 ≤ x 0, x = equilibrium P hR (x 0) h := by
  have hα := P.alpha_pos; have := P.muFB_pos; have := P.b_pos; have := P.muB_pos
  have := P.LP_pos; have := P.muA2_pos; have hRp := P.R_pos; have := P.theta_pos
  have := P.xi_pos; have := P.gam_pos; have := P.omega_pos; have := P.omega_lt_one
  have := P.tauH_pos; have := P.H_pos; have := P.muQH_pos; have := P.tauV_pos; have := P.V_pos
  have := P.muQV_pos; have := P.p_pos; have := P.aH_pos; have := P.muRH_pos; have := P.q_pos
  have := P.aV_pos; have := P.muRV_pos; have := P.S_pos; have := P.muMB_pos
  have h1R : 0 < 1 - P.R := by linarith
  have h1ω : 0 < 1 - P.omega := by linarith
  obtain ⟨hnn, hAle, -⟩ := hx
  have e : ∀ i, reducedField P x i = 0 := fun i => congrFun hfx i
  have e0 := e 0; have e1 := e 1; have e2 := e 2; have e3 := e 3; have e4 := e 4
  have e5 := e 5; have e6 := e 6
  simp only [reducedField, Matrix.cons_val_one, Matrix.cons_val] at e1 e2 e3 e4 e5 e6
  have hx3 : x 3 = P.b * P.omega * x 2 / (P.tauH * P.H + P.muQH) := by
    field_simp; linarith
  have hx4 : x 4 = P.b * (1 - P.omega) * x 2 / (P.tauV * P.V + P.muQV) := by
    field_simp; linarith
  have hx5 : x 5 = P.p * P.tauH * P.H * x 3 / (P.aH + P.muRH) := by
    field_simp; linarith
  have hx6 : x 6 = P.q * P.tauV * P.V * x 4 / (P.aV + P.muRV) := by
    field_simp; linarith
  have hs := sum_fed P (x 2)
  rw [← hx3, ← hx4, ← hx5, ← hx6] at hs
  have hx2 : x 2 = P.alpha * x 0 * x 1 / ((P.b + P.muB) * (1 - P.R)) := by
    field_simp; nlinarith
  have hx1 : x 1 = P.theta * P.xi * P.gam * x 0 / (P.alpha * x 0 + P.muFB) := by
    have : 0 < P.alpha * x 0 + P.muFB := by have := hnn 0; positivity
    rw [eq_div_iff this.ne']; linarith
  have hxeq : x = equilibrium P hR (x 0) (hnn 0) := by
    simp only [equilibrium]
    rw [← hx1, ← hx2, ← hx3, ← hx4, ← hx5, ← hx6]
    funext i
    fin_cases i <;> rfl
  have hpos : 0 < x 0 := by
    rcases (hnn 0).lt_or_eq with h | h
    · exact h
    · exfalso
      apply hx0
      funext i
      fin_cases i <;> simp [hx1, hx2, hx3, hx4, hx5, hx6, ← h]
  have hq : (1 / P.LP * P.rhoD hR + 1) * x 0 ^ 2 + (P.Gamma + P.Delta - P.rhoD hR) * x 0 +
      P.Gamma * P.Delta = 0 := by
    have h0 := field0_equilibrium P hR (x 0) (hnn 0)
    rw [← hxeq, e0] at h0
    have hne : P.muA2 * x 0 / (x 0 + P.Delta) ≠ 0 := by
      have := P.Delta_pos; positivity
    have := mul_eq_zero.1 (neg_eq_zero.1 h0.symm)
    tauto
  refine ⟨hpos, ?_, hq, hnn 0, hxeq⟩
  have := root_lt P.Gamma P.Delta (1 / P.LP) (P.rhoD hR) (x 0) P.Gamma_pos P.Delta_pos
    (by positivity) (P.rhoD_pos hR) hpos hq
  simpa using this

-- Every root `A` in `(0, L_P)` gives an equilibrium `x*(A)` in `Ω`.
private theorem equilibrium_root (P : Params) (hR : P.R < 1) (A : ℝ) (hA : 0 < A)
    (hAL : A < P.LP)
    (hq : (1 / P.LP * P.rhoD hR + 1) * A ^ 2 + (P.Gamma + P.Delta - P.rhoD hR) * A +
      P.Gamma * P.Delta = 0) :
    equilibrium P hR A hA.le ∈ omegaSet P ∧ reducedField P (equilibrium P hR A hA.le) = 0 := by
  have hα := P.alpha_pos; have := P.muFB_pos; have := P.b_pos; have := P.muB_pos
  have := P.LP_pos; have := P.muA2_pos; have hRp := P.R_pos; have := P.theta_pos
  have := P.xi_pos; have := P.gam_pos; have := P.omega_pos; have := P.omega_lt_one
  have := P.tauH_pos; have := P.H_pos; have := P.muQH_pos; have := P.tauV_pos; have := P.V_pos
  have := P.muQV_pos; have := P.p_pos; have := P.aH_pos; have := P.muRH_pos; have := P.q_pos
  have := P.aV_pos; have := P.muRV_pos; have := P.S_pos; have := P.muMB_pos
  have h1R : 0 < 1 - P.R := by linarith
  have h1ω : 0 < 1 - P.omega := by linarith
  have hden : 0 < P.alpha * A + P.muFB := by positivity
  set F := P.theta * P.xi * P.gam * A / (P.alpha * A + P.muFB) with hFdef
  set B := P.alpha * A * F / ((P.b + P.muB) * (1 - P.R)) with hBdef
  set QH := P.b * P.omega * B / (P.tauH * P.H + P.muQH) with hQHdef
  set QV := P.b * (1 - P.omega) * B / (P.tauV * P.V + P.muQV) with hQVdef
  have hF : F * (P.alpha * A + P.muFB) = P.theta * P.xi * P.gam * A :=
    div_mul_cancel₀ _ hden.ne'
  have hB : B * ((P.b + P.muB) * (1 - P.R)) = P.alpha * A * F :=
    div_mul_cancel₀ _ (by positivity)
  have hQH : QH * (P.tauH * P.H + P.muQH) = P.b * P.omega * B := div_mul_cancel₀ _ (by positivity)
  have hQV : QV * (P.tauV * P.V + P.muQV) = P.b * (1 - P.omega) * B :=
    div_mul_cancel₀ _ (by positivity)
  have hRH : P.p * P.tauH * P.H * QH / (P.aH + P.muRH) * (P.aH + P.muRH) =
      P.p * P.tauH * P.H * QH := div_mul_cancel₀ _ (by positivity)
  have hRV : P.q * P.tauV * P.V * QV / (P.aV + P.muRV) * (P.aV + P.muRV) =
      P.q * P.tauV * P.V * QV := div_mul_cancel₀ _ (by positivity)
  have hs := sum_fed P B
  refine ⟨⟨fun i => ?_, ?_, ?_⟩, ?_⟩
  · fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      equilibrium, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> positivity
  · simpa [equilibrium] using hAL.le
  · simp only [equilibrium, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [div_le_div_iff₀ hden P.S_pos]
    unfold Params.alpha
    have : 0 < P.S * P.xi * P.gam / P.muMB * A := by positivity
    field_simp
    nlinarith [mul_pos (mul_pos P.theta_pos P.muMB_pos) P.muFB_pos,
      mul_pos (mul_pos (mul_pos P.theta_pos P.xi_pos) P.gam_pos) P.muMB_pos]
  · funext i
    fin_cases i
    · have h0 := field0_equilibrium P hR A hA.le
      simp only [Fin.zero_eta, Pi.zero_apply]
      rw [h0, hq, mul_zero, neg_zero]
    all_goals simp only [Fin.mk_one, Fin.reduceFinMk, Fin.isValue, reducedField, equilibrium,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.zero_apply]
    · linear_combination -hF
    · rw [add_assoc, hs]
      linear_combination -hB
    · linear_combination -hQH
    · linear_combination -hQV
    · linear_combination -hRH
    · linear_combination -hRV

/-- **Equilibria of the reduced model.** For the parameters of the mosquito model with
$\mathcal R < 1$, let $\rho \mathcal D$, $\Gamma$ and $\Delta$ be the recruitment threshold
parameter and the scaled aquatic and female losses, $l = 1 / L_P$, and $\mathbf x^*(A)$ the
equilibrium with aquatic level $A$. The extinction state $\mathbf 0$ is an equilibrium of the
reduced model. Every other equilibrium $x$ in $\Omega$ has aquatic level $A$ with $0 < A < L_P$
solving

$$(l \rho \mathcal D + 1) A^2 + (\Gamma + \Delta - \rho \mathcal D) A + \Gamma \Delta = 0,$$

and is $x = \mathbf x^*(A)$. Conversely, for every root $A$ of this quadratic with $0 < A < L_P$,
$\mathbf x^*(A)$ is an equilibrium in $\Omega$.

Source: as stated on the repository page [Vector Allee effect in a mating and blood-meal mosquito model](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/population-dynamics/evolutionary-games-graphs-and-within-host-models/ecological-stochastic-and-evolutionary-models/ecological-interaction-models/allee-dynamics-in-gonotrophic-cycle-mosquito-models/vector-allee-effect-in-a-mating-and-blood-meal-mosquito-model.md),
which credits [J. Banasiak, Bime M. Ghakanyuy and Gideon A. Ngwa, *A vector Allee effect in
mosquito dynamics* (numbering as in arXiv:2411.06551: Section 2.1, Lemma 3.1, Theorems 3.1–3.4,
Corollary 3.1 and Theorem 4.1)][banasiak2025vector] (not read; unverified). -/
theorem equilibria (P : Params) (hR : P.R < 1) :
    reducedField P 0 = 0 ∧
      (∀ x ∈ omegaSet P, x ≠ 0 → reducedField P x = 0 →
        0 < x 0 ∧ x 0 < P.LP ∧
          (1 / P.LP * P.rhoD hR + 1) * x 0 ^ 2 + (P.Gamma + P.Delta - P.rhoD hR) * x 0 +
            P.Gamma * P.Delta = 0 ∧
          ∃ h : 0 ≤ x 0, x = equilibrium P hR (x 0) h) ∧
      ∀ A (hA : 0 < A), A < P.LP →
        (1 / P.LP * P.rhoD hR + 1) * A ^ 2 + (P.Gamma + P.Delta - P.rhoD hR) * A +
          P.Gamma * P.Delta = 0 →
        equilibrium P hR A hA.le ∈ omegaSet P ∧ reducedField P (equilibrium P hR A hA.le) = 0 := by
  refine ⟨?_, fun x hx hx0 hfx => eq_zero_imp P hR x hx hx0 hfx,
    fun A hA hAL hq => equilibrium_root P hR A hA hAL hq⟩
  funext i
  fin_cases i <;> simp [reducedField]

-- Below the larger threshold root, the equilibrium quadratic has no positive root.
private theorem quad_ne_zero_of_lt (Γ Δ l x A : ℝ) (hΓ : 0 < Γ) (hΔ : 0 < Δ) (hl : 0 < l)
    (hx : 0 < x) (hA : 0 < A)
    (h : x < Γ + Δ + 2 * l * Γ * Δ + 2 * Real.sqrt (Γ * Δ + l * (Γ + Δ) * Γ * Δ +
      l ^ 2 * Γ ^ 2 * Δ ^ 2)) :
    (l * x + 1) * A ^ 2 + (Γ + Δ - x) * A + Γ * Δ ≠ 0 := by
  intro hq
  have hd := disc_eq Γ Δ l x hΓ hΔ hl
  have hsq : (Γ + Δ - x) ^ 2 - 4 * (l * x + 1) * (Γ * Δ) =
      (2 * (l * x + 1) * A + (Γ + Δ - x)) ^ 2 := by linear_combination (-4 * (l * x + 1)) * hq
  have hs : l * Γ * Δ < Real.sqrt (Γ * Δ + l * (Γ + Δ) * Γ * Δ + l ^ 2 * Γ ^ 2 * Δ ^ 2) := by
    rw [Real.lt_sqrt (by positivity)]
    nlinarith [mul_pos hΓ hΔ, mul_pos (mul_pos hl (add_pos hΓ hΔ)) (mul_pos hΓ hΔ)]
  have hD : 0 ≤ (x - (Γ + Δ + 2 * l * Γ * Δ + 2 * Real.sqrt (Γ * Δ + l * (Γ + Δ) * Γ * Δ +
        l ^ 2 * Γ ^ 2 * Δ ^ 2))) * (x - (Γ + Δ + 2 * l * Γ * Δ - 2 * Real.sqrt (Γ * Δ +
        l * (Γ + Δ) * Γ * Δ + l ^ 2 * Γ ^ 2 * Δ ^ 2))) := by
    rw [← hd, hsq]; positivity
  have h2 : x - (Γ + Δ + 2 * l * Γ * Δ - 2 * Real.sqrt (Γ * Δ + l * (Γ + Δ) * Γ * Δ +
      l ^ 2 * Γ ^ 2 * Δ ^ 2)) ≤ 0 := by nlinarith
  have hxl : x < Γ + Δ := by linarith
  nlinarith [mul_pos (mul_pos hl hx) (pow_pos hA 2), mul_pos hΓ hΔ, mul_pos (sub_pos.2 hxl) hA,
    pow_pos hA 2]

private theorem equilibrium_congr (P : Params) (hR : P.R < 1) {A A' : ℝ} (h : A = A')
    (hA : 0 ≤ A) (hA' : 0 ≤ A') : equilibrium P hR A hA = equilibrium P hR A' hA' := by
  subst h; rfl

-- The coordinates of `x*(A)` are positive and strictly increasing in `A > 0`.
private theorem equilibrium_mono (P : Params) (hR : P.R < 1) {A A' : ℝ} (hA : 0 < A)
    (hAA' : A < A') (i : Fin 7) :
    0 < equilibrium P hR A hA.le i ∧
      equilibrium P hR A hA.le i < equilibrium P hR A' (hA.trans hAA').le i := by
  have hα := P.alpha_pos; have := P.muFB_pos; have := P.b_pos; have := P.muB_pos
  have hRp := P.R_pos; have := P.theta_pos; have := P.xi_pos; have := P.gam_pos
  have := P.omega_pos; have := P.omega_lt_one; have := P.tauH_pos; have := P.H_pos
  have := P.muQH_pos; have := P.tauV_pos; have := P.V_pos; have := P.muQV_pos; have := P.p_pos
  have := P.aH_pos; have := P.muRH_pos; have := P.q_pos; have := P.aV_pos; have := P.muRV_pos
  have h1R : 0 < 1 - P.R := by linarith
  have h1ω : 0 < 1 - P.omega := by linarith
  have hA' : 0 < A' := hA.trans hAA'
  have hF : P.theta * P.xi * P.gam * A / (P.alpha * A + P.muFB) <
      P.theta * P.xi * P.gam * A' / (P.alpha * A' + P.muFB) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos (mul_pos (mul_pos (mul_pos P.theta_pos P.xi_pos) P.gam_pos) P.muFB_pos)
      (sub_pos.2 hAA')]
  have hF0 : 0 < P.theta * P.xi * P.gam * A / (P.alpha * A + P.muFB) := by positivity
  have hAF : P.alpha * A * (P.theta * P.xi * P.gam * A / (P.alpha * A + P.muFB)) <
      P.alpha * A' * (P.theta * P.xi * P.gam * A' / (P.alpha * A' + P.muFB)) := by
    have := mul_lt_mul hAA' hF.le hF0 hA'.le
    nlinarith
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
    equilibrium, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
    refine ⟨by positivity, ?_⟩ <;> gcongr

-- At the threshold the quadratic has the double root `A₁₂`; above it, two roots `A₁ < A₂`.
private theorem roots_at (P : Params) (hR : P.R < 1) :
    let Q := fun A : ℝ => (1 / P.LP * P.rhoD hR + 1) * A ^ 2 +
      (P.Gamma + P.Delta - P.rhoD hR) * A + P.Gamma * P.Delta
    (P.rhoD hR = P.Nstar → ∃ A₁₂, 0 < A₁₂ ∧ A₁₂ < P.LP ∧ ∀ A, Q A = 0 ↔ A = A₁₂) ∧
    (P.Nstar < P.rhoD hR → ∃ A₁ A₂, 0 < A₁ ∧ A₁ < A₂ ∧ A₂ < P.LP ∧
      ∀ A, Q A = 0 ↔ A = A₁ ∨ A = A₂) := by
  intro Q
  have hΓ := P.Gamma_pos; have hΔ := P.Delta_pos; have hLP := P.LP_pos
  have hl : 0 < 1 / P.LP := by positivity
  have hx := P.rhoD_pos hR
  have ha : 0 < 1 / P.LP * P.rhoD hR + 1 := by positivity
  have hs0 := Real.sqrt_nonneg (P.Gamma * P.Delta + 1 / P.LP * (P.Gamma + P.Delta) * P.Gamma *
    P.Delta + (1 / P.LP) ^ 2 * P.Gamma ^ 2 * P.Delta ^ 2)
  have hNgt : P.Gamma + P.Delta < P.Nstar := by
    unfold Params.Nstar; nlinarith [mul_pos (mul_pos hl hΓ) hΔ]
  have hd := disc_eq P.Gamma P.Delta (1 / P.LP) (P.rhoD hR) hΓ hΔ hl
  have hroot : ∀ A, 0 < A → Q A = 0 → A < P.LP := fun A hA hq => by
    have := root_lt P.Gamma P.Delta (1 / P.LP) (P.rhoD hR) A hΓ hΔ hl hx hA hq
    simpa using this
  constructor
  · intro h
    have hD : (P.Gamma + P.Delta - P.rhoD hR) ^ 2 -
        4 * (1 / P.LP * P.rhoD hR + 1) * (P.Gamma * P.Delta) = 0 := by
      rw [hd, h]; unfold Params.Nstar; ring
    have hb : 0 < P.rhoD hR - P.Gamma - P.Delta := by linarith
    have hw : 2 * (1 / P.LP * P.rhoD hR + 1) * (1 / (2 * (1 / P.LP * P.rhoD hR + 1))) = 1 := by
      field_simp
    have key : ∀ A, Q A = (1 / P.LP * P.rhoD hR + 1) *
        (A - (P.rhoD hR - P.Gamma - P.Delta) * (1 / (2 * (1 / P.LP * P.rhoD hR + 1)))) ^ 2 :=
      fun A => by
        simp only [Q]
        linear_combination ((P.rhoD hR - P.Gamma - P.Delta) * A - P.Gamma * P.Delta *
          (2 * (1 / P.LP * P.rhoD hR + 1) * (1 / (2 * (1 / P.LP * P.rhoD hR + 1))) + 1)) * hw -
          ((1 / P.LP * P.rhoD hR + 1) * (1 / (2 * (1 / P.LP * P.rhoD hR + 1))) ^ 2) * hD
    refine ⟨(P.rhoD hR - P.Gamma - P.Delta) * (1 / (2 * (1 / P.LP * P.rhoD hR + 1))),
      by positivity, ?_, fun A => ?_⟩
    · apply hroot _ (by positivity)
      rw [key]; ring
    · rw [key]
      constructor
      · intro h0
        have := (mul_eq_zero.1 h0).resolve_left ha.ne'
        linarith [pow_eq_zero_iff (n := 2) two_ne_zero |>.1 this]
      · intro h0; rw [h0]; ring
  · intro h
    have hN' : P.Gamma + P.Delta + 2 * (1 / P.LP) * P.Gamma * P.Delta - 2 * Real.sqrt
        (P.Gamma * P.Delta + 1 / P.LP * (P.Gamma + P.Delta) * P.Gamma * P.Delta +
          (1 / P.LP) ^ 2 * P.Gamma ^ 2 * P.Delta ^ 2) ≤ P.Nstar := by
      unfold Params.Nstar; linarith
    have hDpos : 0 < (P.Gamma + P.Delta - P.rhoD hR) ^ 2 -
        4 * (1 / P.LP * P.rhoD hR + 1) * (P.Gamma * P.Delta) := by
      rw [hd]
      apply mul_pos
      · unfold Params.Nstar at h; linarith
      · linarith
    set D := (P.Gamma + P.Delta - P.rhoD hR) ^ 2 -
        4 * (1 / P.LP * P.rhoD hR + 1) * (P.Gamma * P.Delta) with hDdef
    have hsD := Real.sq_sqrt hDpos.le
    have hspos := Real.sqrt_pos.2 hDpos
    have hb : 0 < P.rhoD hR - P.Gamma - P.Delta := by linarith
    have hslt : Real.sqrt D < P.rhoD hR - P.Gamma - P.Delta := by
      by_contra hc
      push Not at hc
      nlinarith [mul_pos (mul_pos ha hΓ) hΔ]
    have hw : 2 * (1 / P.LP * P.rhoD hR + 1) * (1 / (2 * (1 / P.LP * P.rhoD hR + 1))) = 1 := by
      field_simp
    have key : ∀ A, Q A = (1 / P.LP * P.rhoD hR + 1) *
        (A - (P.rhoD hR - P.Gamma - P.Delta - Real.sqrt D) *
          (1 / (2 * (1 / P.LP * P.rhoD hR + 1)))) *
        (A - (P.rhoD hR - P.Gamma - P.Delta + Real.sqrt D) *
          (1 / (2 * (1 / P.LP * P.rhoD hR + 1)))) :=
      fun A => by
        simp only [Q]
        linear_combination ((P.rhoD hR - P.Gamma - P.Delta) * A - P.Gamma * P.Delta *
          (2 * (1 / P.LP * P.rhoD hR + 1) * (1 / (2 * (1 / P.LP * P.rhoD hR + 1))) + 1)) * hw +
          ((1 / P.LP * P.rhoD hR + 1) * (1 / (2 * (1 / P.LP * P.rhoD hR + 1))) ^ 2) * hsD
    have hw0 : 0 < 1 / (2 * (1 / P.LP * P.rhoD hR + 1)) := by positivity
    have h1 : 0 < (P.rhoD hR - P.Gamma - P.Delta - Real.sqrt D) *
        (1 / (2 * (1 / P.LP * P.rhoD hR + 1))) := mul_pos (by linarith) hw0
    have h12 : (P.rhoD hR - P.Gamma - P.Delta - Real.sqrt D) *
        (1 / (2 * (1 / P.LP * P.rhoD hR + 1))) < (P.rhoD hR - P.Gamma - P.Delta + Real.sqrt D) *
        (1 / (2 * (1 / P.LP * P.rhoD hR + 1))) := mul_lt_mul_of_pos_right (by linarith) hw0
    refine ⟨_, _, h1, h12, ?_, fun A => ?_⟩
    · apply hroot _ (h1.trans h12)
      rw [key]; ring
    · rw [key]
      constructor
      · intro h0
        rcases mul_eq_zero.1 h0 with h0 | h0
        · left; linarith [(mul_eq_zero.1 h0).resolve_left ha.ne']
        · right; linarith
      · rintro (h0 | h0) <;> rw [h0] <;> ring

/-- **Number of equilibria.** For the parameters of the mosquito model with $\mathcal R < 1$, let
$\rho \mathcal D$ be the recruitment threshold parameter, $N^*$ the Allee threshold and
$\mathbf x^*(A)$ the equilibrium with aquatic level $A$ of the reduced model, and call a state
positive when all its coordinates are. Among the states in $\Omega$:

1. if $\rho \mathcal D < N^*$, the extinction state $\mathbf 0$ is the only equilibrium;
2. if $\rho \mathcal D = N^*$, the equilibria are $\mathbf 0$ and one positive equilibrium
   $\mathbf x^*(A_{12})$, with $0 < A_{12} < L_P$;
3. if $\rho \mathcal D > N^*$, the equilibria are $\mathbf 0$ and two positive equilibria
   $\mathbf x^*(A_1)$ and $\mathbf x^*(A_2)$, with $0 < A_1 < A_2 < L_P$, ordered as
   $\mathbf 0 \ll \mathbf x^*(A_1) \ll \mathbf x^*(A_2)$, where $x \ll y$ means that every
   coordinate of $x$ is smaller than that of $y$.

Source: as stated on the repository page [Vector Allee effect in a mating and blood-meal mosquito model](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/population-dynamics/evolutionary-games-graphs-and-within-host-models/ecological-stochastic-and-evolutionary-models/ecological-interaction-models/allee-dynamics-in-gonotrophic-cycle-mosquito-models/vector-allee-effect-in-a-mating-and-blood-meal-mosquito-model.md),
which credits [J. Banasiak, Bime M. Ghakanyuy and Gideon A. Ngwa, *A vector Allee effect in
mosquito dynamics* (numbering as in arXiv:2411.06551: Section 2.1, Lemma 3.1, Theorems 3.1–3.4,
Corollary 3.1 and Theorem 4.1)][banasiak2025vector] (not read; unverified). -/
theorem equilibria_count (P : Params) (hR : P.R < 1) :
    (P.rhoD hR < P.Nstar → ∀ x ∈ omegaSet P, reducedField P x = 0 ↔ x = 0) ∧
    (P.rhoD hR = P.Nstar → ∃ A, ∃ hA : 0 < A, A < P.LP ∧
      (∀ x ∈ omegaSet P, reducedField P x = 0 ↔ x = 0 ∨ x = equilibrium P hR A hA.le) ∧
      ∀ i, 0 < equilibrium P hR A hA.le i) ∧
    (P.Nstar < P.rhoD hR → ∃ A₁ A₂, ∃ h₁ : 0 < A₁, ∃ h₂ : 0 < A₂, A₁ < A₂ ∧ A₂ < P.LP ∧
      (∀ x ∈ omegaSet P, reducedField P x = 0 ↔
        x = 0 ∨ x = equilibrium P hR A₁ h₁.le ∨ x = equilibrium P hR A₂ h₂.le) ∧
      ∀ i, 0 < equilibrium P hR A₁ h₁.le i ∧
        equilibrium P hR A₁ h₁.le i < equilibrium P hR A₂ h₂.le i) := by
  have hfz := equilibria P hR
  obtain ⟨hEq, hGt⟩ := roots_at P hR
  refine ⟨fun h x hx => ⟨fun hfx => ?_, fun hx0 => hx0 ▸ hfz.1⟩, fun h => ?_, fun h => ?_⟩
  · by_contra hx0
    obtain ⟨hpos, -, hq, -⟩ := eq_zero_imp P hR x hx hx0 hfx
    have hl : 0 < 1 / P.LP := by have := P.LP_pos; positivity
    exact quad_ne_zero_of_lt _ _ _ _ _ P.Gamma_pos P.Delta_pos hl (P.rhoD_pos hR) hpos
      (by unfold Params.Nstar at h; exact h) hq
  · obtain ⟨A, hA, hAL, hQ⟩ := hEq h
    refine ⟨A, hA, hAL, fun x hx => ⟨fun hfx => ?_, ?_⟩, fun i =>
      (equilibrium_mono P hR hA (lt_add_one A) i).1⟩
    · by_cases hx0 : x = 0
      · exact Or.inl hx0
      · obtain ⟨-, -, hq, h0, hxe⟩ := eq_zero_imp P hR x hx hx0 hfx
        exact Or.inr (hxe.trans (equilibrium_congr P hR ((hQ _).1 hq) _ _))
    · rintro (rfl | rfl)
      · exact hfz.1
      · exact (equilibrium_root P hR A hA hAL ((hQ A).2 rfl)).2
  · obtain ⟨A₁, A₂, h₁, h12, hAL, hQ⟩ := hGt h
    refine ⟨A₁, A₂, h₁, h₁.trans h12, h12, hAL, fun x hx => ⟨fun hfx => ?_, ?_⟩,
      fun i => equilibrium_mono P hR h₁ h12 i⟩
    · by_cases hx0 : x = 0
      · exact Or.inl hx0
      · obtain ⟨-, -, hq, h0, hxe⟩ := eq_zero_imp P hR x hx hx0 hfx
        rcases (hQ _).1 hq with h' | h'
        · exact Or.inr (Or.inl (hxe.trans (equilibrium_congr P hR h' _ _)))
        · exact Or.inr (Or.inr (hxe.trans (equilibrium_congr P hR h' _ _)))
    · rintro (rfl | rfl | rfl)
      · exact hfz.1
      · exact (equilibrium_root P hR A₁ h₁ (h12.trans hAL) ((hQ A₁).2 (Or.inl rfl))).2
      · exact (equilibrium_root P hR A₂ (h₁.trans h12) hAL ((hQ A₂).2 (Or.inr rfl))).2

private theorem Nstar_gt (P : Params) : P.Gamma + P.Delta < P.Nstar := by
  have hl : 0 < 1 / P.LP := by have := P.LP_pos; positivity
  have := Real.sqrt_nonneg (P.Gamma * P.Delta + 1 / P.LP * (P.Gamma + P.Delta) * P.Gamma *
    P.Delta + (1 / P.LP) ^ 2 * P.Gamma ^ 2 * P.Delta ^ 2)
  unfold Params.Nstar; nlinarith [mul_pos (mul_pos hl P.Gamma_pos) P.Delta_pos]

-- Roots of a factorized quadratic at `x ≥ N*` lie in `(0, L_P)`.
private theorem factor_roots (P : Params) {x A₁ A₂ : ℝ} (hx : P.Nstar ≤ x) (h12 : A₁ ≤ A₂)
    (hf : ∀ t, (1 / P.LP * x + 1) * t ^ 2 + (P.Gamma + P.Delta - x) * t + P.Gamma * P.Delta =
      (1 / P.LP * x + 1) * (t - A₁) * (t - A₂)) :
    0 < A₁ ∧ A₂ < P.LP ∧ 0 < x ∧
      (1 / P.LP * x + 1) * (A₁ + A₂) = x - P.Gamma - P.Delta ∧
      (1 / P.LP * x + 1) * (A₁ * A₂) = P.Gamma * P.Delta := by
  have hΓ := P.Gamma_pos; have hΔ := P.Delta_pos; have hLP := P.LP_pos
  have hN := Nstar_gt P
  have hx0 : 0 < x := by linarith
  have ha : 0 < 1 / P.LP * x + 1 := by
    have := mul_pos (one_div_pos.2 hLP) hx0; linarith
  have hs : (1 / P.LP * x + 1) * (A₁ + A₂) = -(P.Gamma + P.Delta - x) := by
    have h0 := hf 0; have h1 := hf 1; nlinarith
  have hp : (1 / P.LP * x + 1) * (A₁ * A₂) = P.Gamma * P.Delta := by
    have h0 := hf 0; nlinarith
  have hsum : 0 < A₁ + A₂ := by nlinarith
  have hprod : 0 < A₁ * A₂ := by nlinarith [mul_pos hΓ hΔ]
  have hA₂ : 0 < A₂ := by nlinarith
  have hA₁ : 0 < A₁ := by
    by_contra h; push Not at h; nlinarith
  have hq2 := hf A₂
  rw [sub_self, mul_zero] at hq2
  have := root_lt P.Gamma P.Delta (1 / P.LP) x A₂ hΓ hΔ (by positivity) hx0 hA₂ hq2
  refine ⟨hA₁, by simpa using this, hx0, by linarith, hp⟩

-- The roots of the equilibrium quadratic approach `0` and `L_P` as `x → ∞`.
private theorem roots_limit (P : Params) (ε : ℝ) (hε : 0 < ε) :
    ∃ X, ∀ x B₁ B₂ : ℝ, X ≤ x → B₁ ≤ B₂ →
      (∀ t, (1 / P.LP * x + 1) * t ^ 2 + (P.Gamma + P.Delta - x) * t + P.Gamma * P.Delta =
        (1 / P.LP * x + 1) * (t - B₁) * (t - B₂)) →
      B₁ < ε ∧ P.LP - ε < B₂ := by
  have hΓ := P.Gamma_pos; have hΔ := P.Delta_pos; have hLP := P.LP_pos
  have hN := Nstar_gt P
  refine ⟨max P.Nstar (max (2 * (P.Gamma + P.Delta)) (max P.LP
    (8 * (P.Gamma * P.Delta + (P.Gamma + P.LP) * (P.LP + P.Delta)) / ε + 1))), ?_⟩
  intro x B₁ B₂ hX hB hfB
  have hxN : P.Nstar ≤ x := le_of_max_le_left hX
  have hx2 : 2 * (P.Gamma + P.Delta) ≤ x := le_of_max_le_left (le_of_max_le_right hX)
  have hxL : P.LP ≤ x := le_of_max_le_left (le_of_max_le_right (le_of_max_le_right hX))
  have hxe : 8 * (P.Gamma * P.Delta + (P.Gamma + P.LP) * (P.LP + P.Delta)) / ε + 1 ≤ x :=
    le_of_max_le_right (le_of_max_le_right (le_of_max_le_right hX))
  obtain ⟨hB₁, hB₂, hx0, hs, hp⟩ := factor_roots P hxN hB hfB
  have hεx : 8 * (P.Gamma * P.Delta + (P.Gamma + P.LP) * (P.LP + P.Delta)) < ε * x := by
    rw [div_add_one hε.ne', div_le_iff₀ hε] at hxe; nlinarith
  have ha : 1 / P.LP * x + 1 = (x + P.LP) / P.LP := by field_simp
  rw [ha] at hs hp
  have hs' : (x + P.LP) * (B₁ + B₂) = P.LP * (x - P.Gamma - P.Delta) := by
    field_simp at hs; linarith
  have hp' : (x + P.LP) * (B₁ * B₂) = P.LP * (P.Gamma * P.Delta) := by
    field_simp at hp; linarith
  have hB2 : P.LP / 8 ≤ B₂ := by nlinarith
  have hq := hfB B₂
  rw [sub_self, mul_zero, ha] at hq
  have hq' : x * B₂ * (P.LP - B₂) = P.LP * ((P.Gamma + B₂) * (B₂ + P.Delta)) := by
    field_simp at hq; linarith
  have hB₂0 : 0 < B₂ := hB₁.trans_le hB
  have hK : 0 < (P.Gamma + P.LP) * (P.LP + P.Delta) := by positivity
  have hxB : 0 < x * B₁ := mul_pos hx0 hB₁
  have h1 : x * B₁ * B₂ ≤ P.LP * (P.Gamma * P.Delta) := by
    have := mul_pos (mul_pos hLP hB₁) hB₂0; linarith
  have h2 : x * B₁ * (P.LP / 8) ≤ x * B₁ * B₂ := mul_le_mul_of_nonneg_left hB2 hxB.le
  have h3 : x * B₁ ≤ 8 * (P.Gamma * P.Delta) := by
    by_contra hc; push Not at hc
    have := mul_lt_mul_of_pos_left hc (show 0 < P.LP / 8 by positivity); linarith
  have hL : 0 < P.LP - B₂ := sub_pos.2 hB₂
  have h4 : (P.Gamma + B₂) * (B₂ + P.Delta) ≤ (P.Gamma + P.LP) * (P.LP + P.Delta) :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  have h5 : x * (P.LP / 8) * (P.LP - B₂) ≤ x * B₂ * (P.LP - B₂) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB2 hx0.le) hL.le
  have h7 : x * (P.LP / 8) * (P.LP - B₂) ≤ P.LP * ((P.Gamma + P.LP) * (P.LP + P.Delta)) := by
    have := mul_le_mul_of_nonneg_left h4 hLP.le; linarith
  have h6 : x * (P.LP - B₂) ≤ 8 * ((P.Gamma + P.LP) * (P.LP + P.Delta)) := by
    by_contra hc; push Not at hc
    have := mul_lt_mul_of_pos_left hc (show 0 < P.LP / 8 by positivity); linarith
  have hΓΔ := mul_pos hΓ hΔ
  constructor
  · have : x * B₁ < x * ε := by linarith
    exact lt_of_mul_lt_mul_left this hx0.le
  · have : x * (P.LP - B₂) < x * ε := by linarith
    linarith [lt_of_mul_lt_mul_left this hx0.le]

/-- **Dependence of the positive equilibria on $\rho \mathcal D$.** For the parameters of the
mosquito model, let $\Gamma$ and $\Delta$ be the scaled aquatic and female losses, $l = 1 / L_P$,
$N^*$ the Allee threshold, and, for a real number $x$ in place of $\rho \mathcal D$,
$Q_x(A) = (l x + 1) A^2 + (\Gamma + \Delta - x) A + \Gamma \Delta$ the equilibrium quadratic,
written $Q_x(A) = (l x + 1)(A - A_1(x))(A - A_2(x))$ with $A_1(x) \le A_2(x)$ when $x \ge N^*$.
As $x$ increases from $N^*$ to $\infty$, $A_1(x)$ decreases to $0$ and $A_2(x)$ increases to
$L_P$: if $N^* \le x < y$, then $A_1(y) < A_1(x)$ and $A_2(x) < A_2(y)$; and for every
$\varepsilon > 0$ there is $X$ such that $A_1(x) < \varepsilon$ and $A_2(x) > L_P - \varepsilon$
for all $x \ge X$.

Source: as stated on the repository page [Vector Allee effect in a mating and blood-meal mosquito model](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/population-dynamics/evolutionary-games-graphs-and-within-host-models/ecological-stochastic-and-evolutionary-models/ecological-interaction-models/allee-dynamics-in-gonotrophic-cycle-mosquito-models/vector-allee-effect-in-a-mating-and-blood-meal-mosquito-model.md),
which credits [J. Banasiak, Bime M. Ghakanyuy and Gideon A. Ngwa, *A vector Allee effect in
mosquito dynamics* (numbering as in arXiv:2411.06551: Section 2.1, Lemma 3.1, Theorems 3.1–3.4,
Corollary 3.1 and Theorem 4.1)][banasiak2025vector] (not read; unverified). -/
theorem roots_monotone (P : Params) :
    (∀ x y A₁ A₂ B₁ B₂ : ℝ, P.Nstar ≤ x → x < y → A₁ ≤ A₂ → B₁ ≤ B₂ →
      (∀ t, (1 / P.LP * x + 1) * t ^ 2 + (P.Gamma + P.Delta - x) * t + P.Gamma * P.Delta =
        (1 / P.LP * x + 1) * (t - A₁) * (t - A₂)) →
      (∀ t, (1 / P.LP * y + 1) * t ^ 2 + (P.Gamma + P.Delta - y) * t + P.Gamma * P.Delta =
        (1 / P.LP * y + 1) * (t - B₁) * (t - B₂)) →
      B₁ < A₁ ∧ A₂ < B₂) ∧
    ∀ ε > 0, ∃ X, ∀ x B₁ B₂ : ℝ, X ≤ x → B₁ ≤ B₂ →
      (∀ t, (1 / P.LP * x + 1) * t ^ 2 + (P.Gamma + P.Delta - x) * t + P.Gamma * P.Delta =
        (1 / P.LP * x + 1) * (t - B₁) * (t - B₂)) →
      B₁ < ε ∧ P.LP - ε < B₂ := by
  have hΓ := P.Gamma_pos; have hΔ := P.Delta_pos; have hLP := P.LP_pos
  have hN := Nstar_gt P
  constructor
  · intro x y A₁ A₂ B₁ B₂ hx hxy hA hB hfA hfB
    obtain ⟨hA₁, hA₂, hx0, -, -⟩ := factor_roots P hx hA hfA
    obtain ⟨hB₁, hB₂, -, -, -⟩ := factor_roots P (hx.trans hxy.le) hB hfB
    have hay : 0 < 1 / P.LP * y + 1 := by
      have := mul_pos (one_div_pos.2 hLP) (show 0 < y by linarith); linarith
    have hlA : ∀ t, 0 < t → t < P.LP → 0 < t * (1 - t / P.LP) := fun t ht htl => by
      have : 0 < 1 - t / P.LP := by rw [sub_pos, div_lt_one hLP]; exact htl
      positivity
    have key : ∀ t, (1 / P.LP * y + 1) * (t - B₁) * (t - B₂) =
        (1 / P.LP * x + 1) * (t - A₁) * (t - A₂) - (y - x) * (t * (1 - t / P.LP)) := by
      intro t; rw [← hfA, ← hfB]; field_simp; ring
    have k1 := key A₁; have k2 := key A₂
    have p1 := hlA A₁ hA₁ (by linarith); have p2 := hlA A₂ (by linarith) hA₂
    have hyx : 0 < y - x := by linarith
    have n1 : (1 / P.LP * y + 1) * ((A₁ - B₁) * (A₁ - B₂)) < 0 := by
      have := mul_pos hyx p1; nlinarith
    have n2 : (1 / P.LP * y + 1) * ((A₂ - B₁) * (A₂ - B₂)) < 0 := by
      have := mul_pos hyx p2; nlinarith
    have m1 : (A₁ - B₁) * (A₁ - B₂) < 0 := by
      by_contra h; push Not at h; nlinarith
    have m2 : (A₂ - B₁) * (A₂ - B₂) < 0 := by
      by_contra h; push Not at h; nlinarith
    constructor
    · by_contra h; push Not at h; nlinarith
    · by_contra h; push Not at h; nlinarith
  · exact fun ε hε => roots_limit P ε hε

end Domains.Biology.Ecology.VectorAllee

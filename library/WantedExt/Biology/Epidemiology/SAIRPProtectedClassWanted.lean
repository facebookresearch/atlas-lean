/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Global threshold dynamics of the SAIRP model

The SAIRP model of Silva, Cantin, Cruz, Fonseca-Pinto, Passadouro, Soares dos Santos and Torres
for COVID-19, with susceptible, asymptomatic infected, active infected, removed and protected
classes. `global_threshold_dynamics` states its well-posedness, its equilibria and basic
reproduction number, the global stability of the disease-free equilibrium below the threshold
and of the endemic equilibrium above it, and the alternation between the two equilibria when
the parameters are switched between a subcritical and a supercritical set.

## References

* C. J. Silva, G. Cantin, C. Cruz, R. Fonseca-Pinto, R. Passadouro, E. Soares dos Santos and
  D. F. M. Torres, "Complex network model for COVID-19: human behavior, pseudo-periodic solutions
  and multiple epidemic waves", J. Math. Anal. Appl. 514(2) (2022) 125171,
  https://doi.org/10.1016/j.jmaa.2021.125171.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.SAIRPProtectedClassWanted

open Filter Set Topology

/-- Parameters of the SAIRP model: the recruitment $\Lambda$, the natural death rate $\mu$, the
transmission rate $\beta$, the protected fraction $p$, the relative infectiousness $\theta$ of
asymptomatic individuals, the rate $\phi$ of entering protection, the rate $\omega$ of losing it,
the progression rate $\nu$ from asymptomatic to active infection and the removal rate $\delta$. -/
structure Params where
  Lambda : ℝ
  mu : ℝ
  beta : ℝ
  p : ℝ
  theta : ℝ
  phi : ℝ
  omega : ℝ
  nu : ℝ
  delta : ℝ

/-- The standing assumptions: $\Lambda$, $\mu$, $\beta$, $\phi$, $\omega$, $\nu$, $\delta$ are
positive, $0 < p < 1$ and $\theta \in [0, 1]$. -/
structure ParamHyps (P : Params) : Prop where
  Lambda_pos : 0 < P.Lambda
  mu_pos : 0 < P.mu
  beta_pos : 0 < P.beta
  p_pos : 0 < P.p
  p_lt_one : P.p < 1
  theta_mem : P.theta ∈ Icc (0 : ℝ) 1
  phi_pos : 0 < P.phi
  omega_pos : 0 < P.omega
  nu_pos : 0 < P.nu
  delta_pos : 0 < P.delta

/-- The total population $N = S + A + I + R + P$ of a state $x = (S, A, I, R, P)$, the
coordinates indexed by `0, …, 4` in that order. -/
def total (x : Fin 5 → ℝ) : ℝ :=
  x 0 + x 1 + x 2 + x 3 + x 4

/-- The right-hand side of the SAIRP model at the state $x = (S, A, I, R, P)$:

$$
\begin{aligned}
\dot S &= \Lambda - \beta (1 - p) \frac{\theta A + I}{N} S - \phi p S + \omega P - \mu S, &
\dot A &= \beta (1 - p) \frac{\theta A + I}{N} S - (\nu + \mu) A,\\
\dot I &= \nu A - (\delta + \mu) I, &
\dot R &= \delta I - \mu R, \qquad \dot P = \phi p S - (\omega + \mu) P,
\end{aligned}
$$

with $N = S + A + I + R + P$. -/
noncomputable def field (P : Params) (x : Fin 5 → ℝ) : Fin 5 → ℝ :=
  ![P.Lambda - P.beta * (1 - P.p) * (P.theta * x 1 + x 2) / total x * x 0 - P.phi * P.p * x 0 +
      P.omega * x 4 - P.mu * x 0,
    P.beta * (1 - P.p) * (P.theta * x 1 + x 2) / total x * x 0 - (P.nu + P.mu) * x 1,
    P.nu * x 1 - (P.delta + P.mu) * x 2,
    P.delta * x 2 - P.mu * x 3,
    P.phi * P.p * x 0 - (P.omega + P.mu) * x 4]

/-- $x$ solves the SAIRP model on $[0, \infty)$: at every $t \ge 0$ it has derivative
$\dot x(t) = f(x(t))$, one-sided at $t = 0$. -/
def IsSolution (P : Params) (x : ℝ → Fin 5 → ℝ) : Prop :=
  ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt x (field P (x t)) (Ici 0) t

/-- The region $\Omega$ of states with nonnegative components and $0 < N \le \Lambda / \mu$. -/
def omegaRegion (P : Params) : Set (Fin 5 → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ 0 < total x ∧ total x ≤ P.Lambda / P.mu}

/-- The region $\Gamma$ of states with nonnegative components and $N = \Lambda / \mu$. -/
def gammaRegion (P : Params) : Set (Fin 5 → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ total x = P.Lambda / P.mu}

/-- The disease-free equilibrium
$\Sigma_0 = \big(\frac{\Lambda (\omega + \mu)}{\mu (p\phi + \mu + \omega)}, 0, 0, 0,
\frac{\phi p \Lambda}{\mu (p\phi + \mu + \omega)}\big)$. -/
noncomputable def diseaseFree (P : Params) : Fin 5 → ℝ :=
  ![P.Lambda * (P.omega + P.mu) / (P.mu * (P.p * P.phi + P.mu + P.omega)), 0, 0, 0,
    P.phi * P.p * P.Lambda / (P.mu * (P.p * P.phi + P.mu + P.omega))]

/-- The basic reproduction number
$R_0 = \frac{\beta (1 - p) (\delta\theta + \mu\theta + \nu) (\omega + \mu)}
{(\delta + \mu)(\nu + \mu)(p\phi + \mu + \omega)}$. -/
noncomputable def reproductionNumber (P : Params) : ℝ :=
  P.beta * (1 - P.p) * (P.delta * P.theta + P.mu * P.theta + P.nu) * (P.omega + P.mu) /
    ((P.delta + P.mu) * (P.nu + P.mu) * (P.p * P.phi + P.mu + P.omega))

/-- The new-infection matrix $F$ of the infected classes $(A, I)$ at $\Sigma_0$: the partial
derivatives in $A$ and $I$ of the new infections $\beta (1 - p) (\theta A + I) S / N$ at
$\Sigma_0$, where $S_0 / N_0 = (\omega + \mu) / (p\phi + \mu + \omega)$. -/
noncomputable def newInfectionMatrix (P : Params) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![P.beta * (1 - P.p) * P.theta * ((P.omega + P.mu) / (P.p * P.phi + P.mu + P.omega)),
      P.beta * (1 - P.p) * ((P.omega + P.mu) / (P.p * P.phi + P.mu + P.omega));
    0, 0]

/-- The transition matrix $V$ of the infected classes $(A, I)$: outflow $(\nu + \mu) A$ from $A$,
and inflow $\nu A$ and outflow $(\delta + \mu) I$ for $I$. -/
def transitionMatrix (P : Params) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![P.nu + P.mu, 0; -P.nu, P.delta + P.mu]

/-- $x$ is an endemic equilibrium: an equilibrium with nonnegative components, positive total
population and $A + I > 0$. -/
def IsEndemicEquilibrium (P : Params) (x : Fin 5 → ℝ) : Prop :=
  (∀ i, 0 ≤ x i) ∧ 0 < total x ∧ field P x = 0 ∧ 0 < x 1 + x 2

/-- The basin of attraction of a state $e$ within $\Omega$: the states of $\Omega$ from which a
solution starts and every solution converges to $e$. -/
def basin (P : Params) (e : Fin 5 → ℝ) : Set (Fin 5 → ℝ) :=
  {y ∈ omegaRegion P | (∃ z, IsSolution P z ∧ z 0 = y) ∧
    ∀ z, IsSolution P z → z 0 = y → Tendsto z atTop (𝓝 e)}

/-- The $i$-th phase of a switching schedule with switching times $T_1 < \dots < T_n$ and
$T_0 = 0$: $[T_i, T_{i+1})$ for $i < n$, and $[T_n, \infty)$ for $i = n$. -/
def phase (T : ℕ → ℝ) (n i : ℕ) : Set ℝ :=
  if i < n then Ico (T i) (T (i + 1)) else Ici (T n)

/-- $x$ is the solution under the schedule alternating the parameters $P_0$ (even phases) and
$P_1$ (odd phases) at the switching times $T_1 < \dots < T_n$, with $T_0 = 0$: $x$ is continuous on
$[0, \infty)$, and on each phase it has derivative given by that phase's right-hand side, one-sided
at the phase's start. -/
def IsSwitchedSolution (P₀ P₁ : Params) (T : ℕ → ℝ) (n : ℕ) (x : ℝ → Fin 5 → ℝ) : Prop :=
  ContinuousOn x (Ici 0) ∧ ∀ i ≤ n, ∀ t ∈ phase T n i,
    HasDerivWithinAt x (field (if Even i then P₀ else P₁) (x t)) (phase T n i) t

/-- **Global threshold dynamics of the SAIRP model.** Assume `ParamHyps` (positive $\Lambda$,
$\mu$, $\beta$, $\phi$, $\omega$, $\nu$, $\delta$, $0 < p < 1$ and $\theta \in [0, 1]$). Then:

1. For every initial state in $\Omega$ there is a solution on $[0, \infty)$ that stays in $\Omega$,
   solutions with the same initial state agree on $[0, \infty)$, and $\Omega$ is positively
   invariant.
2. $\Sigma_0$ is an equilibrium and the only one with nonnegative components, positive total
   population and $A = I = 0$; the basic reproduction number, the spectral radius of the
   next-generation matrix $F V^{-1}$ of the infected classes $(A, I)$, is $R_0$; and an endemic
   equilibrium exists and is unique if and only if $R_0 > 1$.
3. If $R_0 < 1$, $\Sigma_0$ is globally asymptotically stable in $\Omega$: it is stable for
   solutions starting in $\Omega$, and attracts all of them. $\Gamma$ is positively invariant,
   and if $R_0 > 1$, the endemic equilibrium $\Sigma_+$ lies in $\Gamma$, is stable for solutions
   starting in $\Gamma$, and attracts every solution starting in $\Gamma$ with $A + I > 0$.
4. Let $P_0$, $P_1$ satisfy `ParamHyps` with $R_0(P_0) < 1 < R_0(P_1)$, let $\Sigma_+$ be the
   endemic equilibrium of $P_1$, and let $x$ be the solution under the schedule alternating $P_0$
   and $P_1$ at times $0 < T_1 < \dots < T_n$, starting in the basin of $\Sigma_0(P_0)$ within
   $\Omega(P_0)$ and such that at each switching time $T_i$ the state lies in the basin, within
   $\Omega$ of the new parameters, of the next target ($\Sigma_+$ for odd $i$, $\Sigma_0(P_0)$ for
   even $i$). Then for any neighbourhoods $U_0$ of $\Sigma_0(P_0)$ and $U_+$ of $\Sigma_+$ and
   each phase $i$, there is a time $s \ge 0$, which does not depend on the later switching
   times, such that every solution $y$ for that phase's parameters with $y(0) = x(T_i)$ lies in
   the neighbourhood of that phase's target at all times $t \ge s$, and $x$ follows it on the
   phase: $x(t) = y(t - T_i)$. So a phase lasting longer than $s$ takes $x$ into that
   neighbourhood, and phases long enough take it alternately into $U_0$ and $U_+$.

The source states global stability of $\Sigma_+$ in all of $\Gamma$; as on the page, the
attraction to $\Sigma_+$ is stated away from the disease-free face $A = I = 0$ of $\Gamma$. The
relative infectiousness $\theta$ ranges over $[0, 1]$, as on the page; the source takes
$\theta > 0$, and the case $\theta = 0$ is not covered by the source.

Source: C. J. Silva, G. Cantin, C. Cruz, R. Fonseca-Pinto, R. Passadouro, E. Soares dos Santos
and D. F. M. Torres, *Complex network model for COVID-19: human behavior, pseudo-periodic
solutions and multiple epidemic waves*, J. Math. Anal. Appl. 514(2) (2022) 125171,
https://doi.org/10.1016/j.jmaa.2021.125171: system (1), Eqs. (4)–(8), (12) and (16), Theorem 1,
Proposition 1, Theorems 3, 4 and 5. -/
theorem_wanted global_threshold_dynamics (P : Params) (hP : ParamHyps P) :
    ((∀ x₀ ∈ omegaRegion P, ∃ x, IsSolution P x ∧ x 0 = x₀ ∧ ∀ t ≥ 0, x t ∈ omegaRegion P) ∧
      (∀ x y, IsSolution P x → IsSolution P y → x 0 ∈ omegaRegion P → x 0 = y 0 →
        ∀ t ≥ 0, x t = y t) ∧
      ∀ x, IsSolution P x → x 0 ∈ omegaRegion P → ∀ t ≥ 0, x t ∈ omegaRegion P) ∧
    (field P (diseaseFree P) = 0 ∧
      (∀ x : Fin 5 → ℝ, (∀ i, 0 ≤ x i) → 0 < total x → x 1 = 0 → x 2 = 0 → field P x = 0 →
        x = diseaseFree P) ∧
      MathlibExt.Biology.Epidemiology.NextGenerationMatrix.R0 (newInfectionMatrix P)
          (transitionMatrix P) = reproductionNumber P ∧
      ((∃! x, IsEndemicEquilibrium P x) ↔ 1 < reproductionNumber P)) ∧
    ((reproductionNumber P < 1 →
        (∀ ε > 0, ∃ η > 0, ∀ x, IsSolution P x → x 0 ∈ omegaRegion P →
          dist (x 0) (diseaseFree P) < η → ∀ t ≥ 0, dist (x t) (diseaseFree P) < ε) ∧
        ∀ x, IsSolution P x → x 0 ∈ omegaRegion P → Tendsto x atTop (𝓝 (diseaseFree P))) ∧
      (∀ x, IsSolution P x → x 0 ∈ gammaRegion P → ∀ t ≥ 0, x t ∈ gammaRegion P) ∧
      (1 < reproductionNumber P → ∀ e, IsEndemicEquilibrium P e →
        e ∈ gammaRegion P ∧
        (∀ ε > 0, ∃ η > 0, ∀ x, IsSolution P x → x 0 ∈ gammaRegion P →
          dist (x 0) e < η → ∀ t ≥ 0, dist (x t) e < ε) ∧
        ∀ x, IsSolution P x → x 0 ∈ gammaRegion P → 0 < x 0 1 + x 0 2 →
          Tendsto x atTop (𝓝 e))) ∧
    ∀ (P₀ P₁ : Params), ParamHyps P₀ → ParamHyps P₁ → reproductionNumber P₀ < 1 →
      1 < reproductionNumber P₁ → ∀ e₁, IsEndemicEquilibrium P₁ e₁ →
      ∀ (T : ℕ → ℝ) (n : ℕ) (x : ℝ → Fin 5 → ℝ), T 0 = 0 → StrictMono T →
        IsSwitchedSolution P₀ P₁ T n x → x 0 ∈ basin P₀ (diseaseFree P₀) →
        (∀ i, 1 ≤ i → i ≤ n →
          x (T i) ∈ (if Even i then basin P₀ (diseaseFree P₀) else basin P₁ e₁)) →
        ∀ U₀ ∈ 𝓝 (diseaseFree P₀), ∀ U₁ ∈ 𝓝 e₁, ∀ i ≤ n, ∃ s ≥ 0, ∀ y : ℝ → Fin 5 → ℝ,
          IsSolution (if Even i then P₀ else P₁) y → y 0 = x (T i) →
          (∀ t ≥ s, y t ∈ (if Even i then U₀ else U₁)) ∧ ∀ t ∈ phase T n i, x t = y (t - T i)

end WantedExt.Biology.Epidemiology.SAIRPProtectedClassWanted

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.NextGenerationMatrix

import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# A hepatitis B model with vaccination and carriers

The right-hand sides of a six-class hepatitis B model with vaccination and chronic carriers, its
disease-free state, and its basic reproduction number by the next-generation method.

## Main results

* For all parameters, the right-hand sides summed over the six classes are
  $\delta - \mu_1 B - \mu_2 M + \delta d r (M - C)$, where $B$ is the total population.
* For nonnegative parameters with $\mu_1 > 0$, the disease-free state is the only zero of the
  right-hand sides with no acutely infected, latent or carrier individuals.
* For nonnegative parameters with $\mu_1 > 0$ and $\mu_1 + \mu_2 + a + m > r \delta d$, the
  new-infection matrix at the disease-free state is nonnegative, the transition matrix is a
  nonsingular M-matrix, and the spectral radius of the next-generation matrix is
  $\delta \beta \gamma (\mu_1 + e + n a)(w + d \mu_1) / (\mu_1 (\mu_1 + \gamma)(\mu_1 + e)
  (w + k + \mu_1)(\mu_1 + \mu_2 + a + m - r \delta d))$.
-/

public section

open Matrix

namespace Domains.Biology.Epidemiology.HepatitisBVaccinationCarriers

open MathlibExt.Biology.Epidemiology

-- Main's Caputo modules (`MathlibExt.Analysis.Calculus.CaputoDeriv` and its companions) concern
-- the continuous-time Caputo derivative, not the variable-order Caputo difference operator of
-- the model, so they are not used. The reproduction number is main's next-generation value
-- `MathlibExt.Biology.Epidemiology.NextGenerationMatrix.R0`.

/-- **Parameters of the hepatitis B model with vaccination and carriers.** The thirteen parameters
of the model: the recruitment $\delta$, the rate $d$ of births without successful vaccination, the
infected rate $r$ of mothers, the vaccination rate $k$, the waning rate $w$ of vaccine immunity, the
relative infectiousness $n$ of carriers, the natural mortality $\mu_1$, the disease-induced
mortality $\mu_2$, the transmission rate $\beta$, and the rates $\gamma$, $a$, $m$ and $e$ at which
acutely infected individuals become latent, latent individuals become carriers, latent individuals
recover and carriers recover. All of them are nonnegative, and $\mu_1$ is positive.

The repository page glosses all parameters except $\beta$, $\gamma$, $a$, $m$ and $e$, whose glosses
here are read from the model's equations. The repository page states no sign conditions on the
parameters; their nonnegativity and the positivity of $\mu_1$ are assumed here.

Source: as defined on the repository page `graph/roadmap/Biology/epidemiology/`
`treatment-resistance-and-immune-escape/within-host-viral-dynamics/`
`within-host-and-pathogen-specific-models/hepatitis-b-transmission-models/`
`reproduction-number-of-a-hepatitis-b-model-with-vaccination-and-carriers.md`, which credits
[M. Boukhobza, A. Debbouche, L. Shangerganesh and D. F. M. Torres, *Modeling the
dynamics of the Hepatitis B virus via a variable-order discrete system* (Section 1
(model))][boukhobza2024modeling] (not read; unverified). -/
structure Parameters where
  /-- The recruitment $\delta$. -/
  δ : ℝ
  /-- The rate $d$ of births without successful vaccination. -/
  d : ℝ
  /-- The infected rate $r$ of mothers. -/
  r : ℝ
  /-- The vaccination rate $k$. -/
  k : ℝ
  /-- The waning rate $w$ of vaccine immunity. -/
  w : ℝ
  /-- The relative infectiousness $n$ of carriers. -/
  n : ℝ
  /-- The natural mortality $\mu_1$. -/
  μ₁ : ℝ
  /-- The disease-induced mortality $\mu_2$. -/
  μ₂ : ℝ
  /-- The transmission rate $\beta$. -/
  β : ℝ
  /-- The rate $\gamma$ at which acutely infected individuals become latent. -/
  γ : ℝ
  /-- The rate $a$ at which latent individuals become carriers. -/
  a : ℝ
  /-- The rate $m$ at which latent individuals recover. -/
  m : ℝ
  /-- The rate $e$ at which carriers recover. -/
  e : ℝ
  /-- The recruitment $\delta$ is nonnegative. -/
  δ_nonneg : 0 ≤ δ
  /-- The rate $d$ is nonnegative. -/
  d_nonneg : 0 ≤ d
  /-- The rate $r$ is nonnegative. -/
  r_nonneg : 0 ≤ r
  /-- The vaccination rate $k$ is nonnegative. -/
  k_nonneg : 0 ≤ k
  /-- The waning rate $w$ is nonnegative. -/
  w_nonneg : 0 ≤ w
  /-- The relative infectiousness $n$ is nonnegative. -/
  n_nonneg : 0 ≤ n
  /-- The natural mortality $\mu_1$ is positive. -/
  μ₁_pos : 0 < μ₁
  /-- The disease-induced mortality $\mu_2$ is nonnegative. -/
  μ₂_nonneg : 0 ≤ μ₂
  /-- The transmission rate $\beta$ is nonnegative. -/
  β_nonneg : 0 ≤ β
  /-- The rate $\gamma$ is nonnegative. -/
  γ_nonneg : 0 ≤ γ
  /-- The rate $a$ is nonnegative. -/
  a_nonneg : 0 ≤ a
  /-- The rate $m$ is nonnegative. -/
  m_nonneg : 0 ≤ m
  /-- The rate $e$ is nonnegative. -/
  e_nonneg : 0 ≤ e

/-- **Right-hand sides of the hepatitis B model with vaccination and carriers.** For parameters as
in the model (the recruitment $\delta$, the rate $d$ of births without successful vaccination, the
infected rate $r$ of mothers, the vaccination rate $k$, the waning rate $w$ of vaccine immunity, the
relative infectiousness $n$ of carriers, the natural and disease-induced mortalities $\mu_1$ and
$\mu_2$, the transmission rate $\beta$, and the transfer rates $\gamma$, $a$, $m$ and $e$), and the
numbers $S$, $A$, $M$, $C$, $R$ and $V$ of susceptible, acutely infected, latent, carrier, recovered
and vaccinated individuals, the right-hand sides are

$$\begin{aligned}
f_S &= \delta d (1 - r C) + w V - (\mu_1 + \beta M + n \beta C + k) S,\\
f_A &= (\beta M + n \beta C) S - (\mu_1 + \gamma) A,\\
f_M &= \gamma A + (\delta d r - \mu_1 - \mu_2 - a - m) M,\\
f_C &= a M - (e + \mu_1) C,\\
f_R &= m M + e C - \mu_1 R,\\
f_V &= \delta (1 - d) + k S - (\mu_1 + w) V,
\end{aligned}$$

so that the model is $\Delta^{\alpha(t)} X = f_X$ for each class $X$, with $\Delta^{\alpha(t)}$ the
model's variable-order Caputo difference operator.

Numbering the classes from $0$ in the order $S, A, M, C, R, V$ is the encoding used here.

Source: as defined on the repository page `graph/roadmap/Biology/epidemiology/`
`treatment-resistance-and-immune-escape/within-host-viral-dynamics/`
`within-host-and-pathogen-specific-models/hepatitis-b-transmission-models/`
`reproduction-number-of-a-hepatitis-b-model-with-vaccination-and-carriers.md`, which credits
[M. Boukhobza, A. Debbouche, L. Shangerganesh and D. F. M. Torres, *Modeling the
dynamics of the Hepatitis B virus via a variable-order discrete system* (Section 1
(model))][boukhobza2024modeling] (not read; unverified). -/
def field (p : Parameters) (x : Fin 6 → ℝ) : Fin 6 → ℝ :=
  ![p.δ * p.d * (1 - p.r * x 3) + p.w * x 5 - (p.μ₁ + p.β * x 2 + p.n * p.β * x 3 + p.k) * x 0,
    (p.β * x 2 + p.n * p.β * x 3) * x 0 - (p.μ₁ + p.γ) * x 1,
    p.γ * x 1 + (p.δ * p.d * p.r - p.μ₁ - p.μ₂ - p.a - p.m) * x 2,
    p.a * x 2 - (p.e + p.μ₁) * x 3,
    p.m * x 2 + p.e * x 3 - p.μ₁ * x 4,
    p.δ * (1 - p.d) + p.k * x 0 - (p.μ₁ + p.w) * x 5]

/-- **Disease-free state of the hepatitis B model with vaccination and carriers.** For parameters
as in the model (the recruitment $\delta$, the rate $d$ of births without successful vaccination,
the vaccination rate $k$, the waning rate $w$ of vaccine immunity and the natural mortality
$\mu_1 > 0$, among others), the disease-free state is
$E_0 = (S_0, 0, 0, 0, 0, V_0)$ in the order $(S, A, M, C, R, V)$ of the susceptible, acutely
infected, latent, carrier, recovered and vaccinated classes, with

$$S_0 = \frac{\delta (w + d \mu_1)}{\mu_1 (w + k + \mu_1)}, \qquad
V_0 = \frac{\delta (k + (1 - d) \mu_1)}{\mu_1 (w + k + \mu_1)}.$$

The page does not give the value $V_0$; with it $E_0$ is a zero of the model's right-hand sides.

Source: as defined on the repository page `graph/roadmap/Biology/epidemiology/`
`treatment-resistance-and-immune-escape/within-host-viral-dynamics/`
`within-host-and-pathogen-specific-models/hepatitis-b-transmission-models/`
`reproduction-number-of-a-hepatitis-b-model-with-vaccination-and-carriers.md`, which credits
[M. Boukhobza, A. Debbouche, L. Shangerganesh and D. F. M. Torres, *Modeling the
dynamics of the Hepatitis B virus via a variable-order discrete system* (Section 4 ($\mathcal R_0$
by the next-generation matrix; its Theorem 4.1, local stability of the disease-free equilibrium,
is not used here))][boukhobza2024modeling] (not read; unverified). -/
noncomputable def diseaseFreeState (p : Parameters) : Fin 6 → ℝ :=
  ![p.δ * (p.w + p.d * p.μ₁) / (p.μ₁ * (p.w + p.k + p.μ₁)), 0, 0, 0, 0,
    p.δ * (p.k + (1 - p.d) * p.μ₁) / (p.μ₁ * (p.w + p.k + p.μ₁))]

/-- **New-infection rates of the hepatitis B model with vaccination and carriers.** For parameters
as in the model, with the transmission rate $\beta$ and the relative infectiousness $n$ of carriers,
and a state $x = (S, A, M, C, R, V)$ of susceptible, acutely infected, latent, carrier, recovered
and vaccinated numbers, the rates at which new infections appear in the acutely infected, latent and
carrier classes are

$$\mathcal F = \big((\beta M + n \beta C) S,\ 0,\ 0\big).$$

The repository page applies the next-generation method without giving this split of the right-hand
sides.

Source: as defined on the repository page `graph/roadmap/Biology/epidemiology/`
`treatment-resistance-and-immune-escape/within-host-viral-dynamics/`
`within-host-and-pathogen-specific-models/hepatitis-b-transmission-models/`
`reproduction-number-of-a-hepatitis-b-model-with-vaccination-and-carriers.md`, which credits
[M. Boukhobza, A. Debbouche, L. Shangerganesh and D. F. M. Torres, *Modeling the
dynamics of the Hepatitis B virus via a variable-order discrete system* (Section 4 ($\mathcal R_0$
by the next-generation matrix; its Theorem 4.1, local stability of the disease-free equilibrium,
is not used here))][boukhobza2024modeling] (not read; unverified). -/
def newInfections (p : Parameters) (x : Fin 6 → ℝ) : Fin 3 → ℝ :=
  ![(p.β * x 2 + p.n * p.β * x 3) * x 0, 0, 0]

/-- **Other transfers of the hepatitis B model with vaccination and carriers.** For parameters as in
the model, with the natural and disease-induced mortalities $\mu_1$ and $\mu_2$, the rates $\gamma$,
$a$, $m$ and $e$ at which acutely infected individuals become latent, latent individuals become
carriers, latent individuals recover and carriers recover, the recruitment $\delta$, the rate $d$ of
births without successful vaccination and the infected rate $r$ of mothers, and a state
$x = (S, A, M, C, R, V)$ of susceptible, acutely infected, latent, carrier, recovered and vaccinated
numbers, the other transfers of the acutely infected, latent and carrier classes are

$$\mathcal V = \big((\mu_1 + \gamma) A,\ (\mu_1 + \mu_2 + a + m - r \delta d) M - \gamma A,\
(e + \mu_1) C - a M\big),$$

so that the vertical transmission $r \delta d M$ counts among them.

The repository page applies the next-generation method without giving this split of the right-hand
sides.

Source: as defined on the repository page `graph/roadmap/Biology/epidemiology/`
`treatment-resistance-and-immune-escape/within-host-viral-dynamics/`
`within-host-and-pathogen-specific-models/hepatitis-b-transmission-models/`
`reproduction-number-of-a-hepatitis-b-model-with-vaccination-and-carriers.md`, which credits
[M. Boukhobza, A. Debbouche, L. Shangerganesh and D. F. M. Torres, *Modeling the
dynamics of the Hepatitis B virus via a variable-order discrete system* (Section 4 ($\mathcal R_0$
by the next-generation matrix; its Theorem 4.1, local stability of the disease-free equilibrium,
is not used here))][boukhobza2024modeling] (not read; unverified). -/
def transfers (p : Parameters) (x : Fin 6 → ℝ) : Fin 3 → ℝ :=
  ![(p.μ₁ + p.γ) * x 1, -(p.γ * x 1) + (p.μ₁ + p.μ₂ + p.a + p.m - p.r * p.δ * p.d) * x 2,
    -(p.a * x 2) + (p.e + p.μ₁) * x 3]

/-- **New-infection matrix of the hepatitis B model with vaccination and carriers.** For parameters
as in the model, let $\beta$ be the transmission rate, $n$ the relative infectiousness of carriers,
and $S_0 = \delta (w + d \mu_1) / (\mu_1 (w + k + \mu_1))$ the susceptible level of the disease-free
state, with the recruitment $\delta$, the rate $d$ of births without successful vaccination, the
vaccination rate $k$, the waning rate $w$ of vaccine immunity and the natural mortality $\mu_1$. In
the order $(A, M, C)$ of the acutely infected, latent and carrier classes, the new-infection matrix
of the next-generation method is

$$F = \begin{pmatrix} 0 & \beta S_0 & n \beta S_0 \\ 0 & 0 & 0 \\ 0 & 0 & 0 \end{pmatrix}.$$

The repository page writes $F$ in $\rho(F V^{-1})$ but does not give its entries.

Source: as defined on the repository page `graph/roadmap/Biology/epidemiology/`
`treatment-resistance-and-immune-escape/within-host-viral-dynamics/`
`within-host-and-pathogen-specific-models/hepatitis-b-transmission-models/`
`reproduction-number-of-a-hepatitis-b-model-with-vaccination-and-carriers.md`, which credits
[M. Boukhobza, A. Debbouche, L. Shangerganesh and D. F. M. Torres, *Modeling the
dynamics of the Hepatitis B virus via a variable-order discrete system* (Section 4 ($\mathcal R_0$
by the next-generation matrix; its Theorem 4.1, local stability of the disease-free equilibrium,
is not used here))][boukhobza2024modeling] (not read; unverified). -/
noncomputable def newInfectionMatrix (p : Parameters) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, p.β * diseaseFreeState p 0, p.n * p.β * diseaseFreeState p 0; 0, 0, 0; 0, 0, 0]

/-- **Transition matrix of the hepatitis B model with vaccination and carriers.** For parameters as
in the model, let $\mu_1$ and $\mu_2$ be the natural and disease-induced mortalities, $\gamma$, $a$,
$m$ and $e$ the rates at which acutely infected individuals become latent, latent individuals become
carriers, latent individuals recover and carriers recover, $\delta$ the recruitment, $d$ the rate of
births without successful vaccination and $r$ the infected rate of mothers. In the order $(A, M, C)$
of the acutely infected, latent and carrier classes, the transition matrix of the next-generation
method is

$$V = \begin{pmatrix} \mu_1 + \gamma & 0 & 0 \\ -\gamma & \mu_1 + \mu_2 + a + m - r \delta d & 0 \\
0 & -a & e + \mu_1 \end{pmatrix}.$$

The repository page writes $V$ in $\rho(F V^{-1})$ but does not give its entries.

Source: as defined on the repository page `graph/roadmap/Biology/epidemiology/`
`treatment-resistance-and-immune-escape/within-host-viral-dynamics/`
`within-host-and-pathogen-specific-models/hepatitis-b-transmission-models/`
`reproduction-number-of-a-hepatitis-b-model-with-vaccination-and-carriers.md`, which credits
[M. Boukhobza, A. Debbouche, L. Shangerganesh and D. F. M. Torres, *Modeling the
dynamics of the Hepatitis B virus via a variable-order discrete system* (Section 4 ($\mathcal R_0$
by the next-generation matrix; its Theorem 4.1, local stability of the disease-free equilibrium,
is not used here))][boukhobza2024modeling] (not read; unverified). -/
def transitionMatrix (p : Parameters) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![p.μ₁ + p.γ, 0, 0; -p.γ, p.μ₁ + p.μ₂ + p.a + p.m - p.r * p.δ * p.d, 0; 0, -p.a, p.e + p.μ₁]

variable (p : Parameters)

/-- **Right-hand sides of the hepatitis B model, entry by entry.** For parameters as in the model
(the recruitment $\delta$, the rate $d$ of births without successful vaccination, the infected rate
$r$ of mothers, the vaccination rate $k$, the waning rate $w$ of vaccine immunity, the relative
infectiousness $n$ of carriers, the natural and disease-induced mortalities $\mu_1$ and $\mu_2$, the
transmission rate $\beta$, and the rates $\gamma$, $a$, $m$ and $e$ at which acutely infected
individuals become latent, latent individuals become carriers, latent individuals recover and
carriers recover) and a state $x = (S, A, M, C, R, V)$ of susceptible, acutely infected, latent,
carrier, recovered and vaccinated numbers, the six right-hand sides at $x$ are

$$\begin{aligned}
&\delta d (1 - r C) + w V - (\mu_1 + \beta M + n \beta C + k) S, \qquad
(\beta M + n \beta C) S - (\mu_1 + \gamma) A,\\
&\gamma A + (\delta d r - \mu_1 - \mu_2 - a - m) M, \qquad a M - (e + \mu_1) C,\\
&m M + e C - \mu_1 R, \qquad \delta (1 - d) + k S - (\mu_1 + w) V.
\end{aligned}$$

Source: derived here. -/
theorem field_def (x : Fin 6 → ℝ) : field p x =
    ![p.δ * p.d * (1 - p.r * x 3) + p.w * x 5 - (p.μ₁ + p.β * x 2 + p.n * p.β * x 3 + p.k) * x 0,
      (p.β * x 2 + p.n * p.β * x 3) * x 0 - (p.μ₁ + p.γ) * x 1,
      p.γ * x 1 + (p.δ * p.d * p.r - p.μ₁ - p.μ₂ - p.a - p.m) * x 2,
      p.a * x 2 - (p.e + p.μ₁) * x 3,
      p.m * x 2 + p.e * x 3 - p.μ₁ * x 4,
      p.δ * (1 - p.d) + p.k * x 0 - (p.μ₁ + p.w) * x 5] := by
  rw [field]

/-- **Disease-free state of the hepatitis B model, entry by entry.** For parameters as in the model,
with the recruitment $\delta$, the rate $d$ of births without successful vaccination, the
vaccination rate $k$, the waning rate $w$ of vaccine immunity and the natural mortality $\mu_1$, the
disease-free state is, in the order $(S, A, M, C, R, V)$,

$$\Big(\frac{\delta (w + d \mu_1)}{\mu_1 (w + k + \mu_1)}, 0, 0, 0, 0,
\frac{\delta (k + (1 - d) \mu_1)}{\mu_1 (w + k + \mu_1)}\Big).$$

Source: derived here. -/
theorem diseaseFreeState_def : diseaseFreeState p =
    ![p.δ * (p.w + p.d * p.μ₁) / (p.μ₁ * (p.w + p.k + p.μ₁)), 0, 0, 0, 0,
      p.δ * (p.k + (1 - p.d) * p.μ₁) / (p.μ₁ * (p.w + p.k + p.μ₁))] := by
  rw [diseaseFreeState]

/-- **New-infection rates of the hepatitis B model, entry by entry.** For parameters as in the
model, with the transmission rate $\beta$ and the relative infectiousness $n$ of carriers, and a
state $x = (S, A, M, C, R, V)$ of susceptible, acutely infected, latent, carrier, recovered and
vaccinated numbers, the rates of new infections in the acutely infected, latent and carrier classes
at $x$ are $((\beta M + n \beta C) S, 0, 0)$.

Source: derived here. -/
theorem newInfections_def (x : Fin 6 → ℝ) :
    newInfections p x = ![(p.β * x 2 + p.n * p.β * x 3) * x 0, 0, 0] := by
  rw [newInfections]

/-- **Other transfers of the hepatitis B model, entry by entry.** For parameters as in the model,
with the natural and disease-induced mortalities $\mu_1$ and $\mu_2$, the transfer rates $\gamma$,
$a$, $m$ and $e$, the recruitment $\delta$, the rate $d$ of births without successful vaccination
and the infected rate $r$ of mothers, and a state $x = (S, A, M, C, R, V)$ of susceptible, acutely
infected, latent, carrier, recovered and vaccinated numbers, the other transfers of the acutely
infected, latent and carrier classes at $x$ are

$$\mathcal V = \big((\mu_1 + \gamma) A,\ (\mu_1 + \mu_2 + a + m - r \delta d) M - \gamma A,\
(e + \mu_1) C - a M\big).$$

Source: derived here. -/
theorem transfers_def (x : Fin 6 → ℝ) : transfers p x =
    ![(p.μ₁ + p.γ) * x 1, -(p.γ * x 1) + (p.μ₁ + p.μ₂ + p.a + p.m - p.r * p.δ * p.d) * x 2,
      -(p.a * x 2) + (p.e + p.μ₁) * x 3] := by
  rw [transfers]

/-- **New-infection matrix of the hepatitis B model, entry by entry.** For parameters as in the
model, with the transmission rate $\beta$, the relative infectiousness $n$ of carriers and the
susceptible level $S_0$ of the disease-free state, the new-infection matrix is

$$F = \begin{pmatrix} 0 & \beta S_0 & n \beta S_0 \\ 0 & 0 & 0 \\ 0 & 0 & 0 \end{pmatrix}.$$

Source: derived here. -/
theorem newInfectionMatrix_def : newInfectionMatrix p =
    !![0, p.β * diseaseFreeState p 0, p.n * p.β * diseaseFreeState p 0; 0, 0, 0; 0, 0, 0] := by
  rw [newInfectionMatrix]

/-- **Transition matrix of the hepatitis B model, entry by entry.** For parameters as in the model,
with the natural and disease-induced mortalities $\mu_1$ and $\mu_2$, the transfer rates $\gamma$,
$a$, $m$ and $e$, the recruitment $\delta$, the rate $d$ of births without successful vaccination
and the infected rate $r$ of mothers, the transition matrix is

$$V = \begin{pmatrix} \mu_1 + \gamma & 0 & 0 \\ -\gamma & \mu_1 + \mu_2 + a + m - r \delta d & 0 \\
0 & -a & e + \mu_1 \end{pmatrix}.$$

Source: derived here. -/
theorem transitionMatrix_def : transitionMatrix p =
    !![p.μ₁ + p.γ, 0, 0; -p.γ, p.μ₁ + p.μ₂ + p.a + p.m - p.r * p.δ * p.d, 0;
      0, -p.a, p.e + p.μ₁] := by
  rw [transitionMatrix]

/-! ### The total population and the disease-free state -/

/-- **Total-population equation of the hepatitis B model.** For parameters as in the model, with the
recruitment $\delta$, the natural and disease-induced mortalities $\mu_1$ and $\mu_2$, the rate $d$
of births without successful vaccination and the infected rate $r$ of mothers, and a state
$x = (S, A, M, C, R, V)$ of susceptible, acutely infected, latent, carrier, recovered and vaccinated
numbers with total population $B = S + A + M + C + R + V$, the six right-hand sides at $x$ sum to
$\delta - \mu_1 B - \mu_2 M + \delta d r (M - C)$.

Source: as stated on the repository page `graph/roadmap/Biology/epidemiology/`
`treatment-resistance-and-immune-escape/within-host-viral-dynamics/`
`within-host-and-pathogen-specific-models/hepatitis-b-transmission-models/`
`reproduction-number-of-a-hepatitis-b-model-with-vaccination-and-carriers.md`, which credits
[M. Boukhobza, A. Debbouche, L. Shangerganesh and D. F. M. Torres, *Modeling the
dynamics of the Hepatitis B virus via a variable-order discrete system* (Section 1
(model))][boukhobza2024modeling] (not read; unverified). -/
theorem sum_field (x : Fin 6 → ℝ) :
    ∑ i, field p x i = p.δ - p.μ₁ * ∑ i, x i - p.μ₂ * x 2 + p.δ * p.d * p.r * (x 2 - x 3) := by
  simp only [field_def, Fin.sum_univ_six, Matrix.cons_val]
  ring

/-- **The susceptible level of the disease-free state is nonnegative.** For parameters as in the
model, with the recruitment $\delta \ge 0$, the rate $d \ge 0$ of births without successful
vaccination, the vaccination rate $k \ge 0$, the waning rate $w \ge 0$ of vaccine immunity and the
natural mortality $\mu_1 > 0$, the susceptible level
$S_0 = \delta (w + d \mu_1) / (\mu_1 (w + k + \mu_1))$ of the disease-free state satisfies
$S_0 \ge 0$.

Source: derived here. -/
theorem diseaseFreeState_zero_nonneg : 0 ≤ diseaseFreeState p 0 := by
  have := p.μ₁_pos
  have := p.δ_nonneg
  have := p.w_nonneg
  have := p.d_nonneg
  have := p.k_nonneg
  rw [diseaseFreeState_def]
  simp only [Matrix.cons_val_zero]
  positivity

/-- **The disease-free state is an equilibrium of the hepatitis B model.** For parameters as in the
model (the recruitment $\delta$, the rate $d$ of births without successful vaccination, the infected
rate $r$ of mothers, the vaccination rate $k$, the waning rate $w$ of vaccine immunity, the relative
infectiousness $n$ of carriers, the natural and disease-induced mortalities $\mu_1$ and $\mu_2$, the
transmission rate $\beta$, and the rates $\gamma$, $a$, $m$ and $e$ at which acutely infected
individuals become latent, latent individuals become carriers, latent individuals recover and
carriers recover), all nonnegative with $\mu_1 > 0$, the disease-free state
$E_0 = (S_0, 0, 0, 0, 0, V_0)$, in the order $(S, A, M, C, R, V)$, with
$S_0 = \delta (w + d \mu_1) / (\mu_1 (w + k + \mu_1))$ and
$V_0 = \delta (k + (1 - d) \mu_1) / (\mu_1 (w + k + \mu_1))$, is a zero of the six right-hand sides
of the model.

Source: derived here. -/
theorem field_diseaseFreeState : field p (diseaseFreeState p) = 0 := by
  have hμ := p.μ₁_pos.ne'
  have hD : p.w + p.k + p.μ₁ ≠ 0 := by linarith [p.w_nonneg, p.k_nonneg, p.μ₁_pos]
  funext i
  rw [field_def, diseaseFreeState_def]
  fin_cases i <;> simp <;> field_simp <;> ring

/-- **The disease-free state is the only equilibrium without infection.** For parameters as in the
model (the recruitment $\delta$, the rate $d$ of births without successful vaccination, the infected
rate $r$ of mothers, the vaccination rate $k$, the waning rate $w$ of vaccine immunity, the relative
infectiousness $n$ of carriers, the natural and disease-induced mortalities $\mu_1$ and $\mu_2$, the
transmission rate $\beta$, and the rates $\gamma$, $a$, $m$ and $e$ at which acutely infected
individuals become latent, latent individuals become carriers, latent individuals recover and
carriers recover), all nonnegative with $\mu_1 > 0$, and a state $x = (S, A, M, C, R, V)$ of
susceptible, acutely infected, latent, carrier, recovered and vaccinated numbers with
$A = M = C = 0$, the six right-hand sides vanish at $x$ if and only if $x$ is the disease-free state
$E_0 = (S_0, 0, 0, 0, 0, V_0)$, in the order $(S, A, M, C, R, V)$, with
$S_0 = \delta (w + d \mu_1) / (\mu_1 (w + k + \mu_1))$ and
$V_0 = \delta (k + (1 - d) \mu_1) / (\mu_1 (w + k + \mu_1))$.

Source: derived here. -/
theorem field_eq_zero_iff (x : Fin 6 → ℝ) (hA : x 1 = 0) (hM : x 2 = 0) (hC : x 3 = 0) :
    field p x = 0 ↔ x = diseaseFreeState p := by
  refine ⟨fun h => ?_, fun h => h ▸ field_diseaseFreeState p⟩
  have hμ := p.μ₁_pos
  have hw := p.w_nonneg
  have hk := p.k_nonneg
  have hD : 0 < p.w + p.k + p.μ₁ := by linarith
  have h0 := congrFun h 0
  have h4 := congrFun h 4
  have h5 := congrFun h 5
  simp only [field_def, hA, hM, hC, Matrix.cons_val, Pi.zero_apply] at h0 h4 h5
  have hR : x 4 = 0 := by
    have : p.μ₁ * x 4 = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left hμ.ne'
  have hS : x 0 = p.δ * (p.w + p.d * p.μ₁) / (p.μ₁ * (p.w + p.k + p.μ₁)) := by
    rw [eq_div_iff (by positivity)]
    linear_combination -(p.μ₁ + p.w) * h0 - p.w * h5
  have hV : x 5 = p.δ * (p.k + (1 - p.d) * p.μ₁) / (p.μ₁ * (p.w + p.k + p.μ₁)) := by
    rw [eq_div_iff (by positivity)]
    linear_combination -p.k * h0 - (p.μ₁ + p.k) * h5
  funext i
  rw [diseaseFreeState_def]
  fin_cases i
  · simpa using hS
  · simpa using hA
  · simpa using hM
  · simpa using hC
  · simpa using hR
  · simpa using hV

/-! ### The next-generation split -/

/-- **Next-generation split of the infected equations.** For parameters as in the model (the
recruitment $\delta$, the rate $d$ of births without successful vaccination, the infected rate $r$
of mothers, the vaccination rate $k$, the waning rate $w$ of vaccine immunity, the relative
infectiousness $n$ of carriers, the natural and disease-induced mortalities $\mu_1$ and $\mu_2$, the
transmission rate $\beta$, and the rates $\gamma$, $a$, $m$ and $e$ at which acutely infected
individuals become latent, latent individuals become carriers, latent individuals recover and
carriers recover) and a state $x = (S, A, M, C, R, V)$ of susceptible, acutely infected, latent,
carrier, recovered and vaccinated numbers, the right-hand sides of the acutely infected, latent and
carrier classes at $x$ are $\mathcal F_i - \mathcal V_i$ for $i = 1, 2, 3$, with the rates
$\mathcal F = ((\beta M + n \beta C) S, 0, 0)$ of new infections and the other transfers

$$\mathcal V = \big((\mu_1 + \gamma) A,\ (\mu_1 + \mu_2 + a + m - r \delta d) M - \gamma A,\
(e + \mu_1) C - a M\big).$$

Source: derived here. -/
theorem field_infected (x : Fin 6 → ℝ) :
    field p x 1 = newInfections p x 0 - transfers p x 0 ∧
      field p x 2 = newInfections p x 1 - transfers p x 1 ∧
      field p x 3 = newInfections p x 2 - transfers p x 2 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [field_def, newInfections_def, transfers_def, Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one] <;>
    ring

-- The embedding `z ↦ E₀ + (0, z₀, z₁, z₂, 0, 0)` of the infected classes at the disease-free
-- state.
private theorem newInfections_comp :
    (fun z : Fin 3 → ℝ => newInfections p (diseaseFreeState p + ![0, z 0, z 1, z 2, 0, 0])) =
      ⇑(LinearMap.toContinuousLinearMap (Matrix.toLin' (newInfectionMatrix p))) := by
  funext z i
  rw [newInfections_def, newInfectionMatrix_def]
  fin_cases i
  · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, diseaseFreeState_def, Fin.isValue,
      Pi.add_apply, cons_val, zero_add, cons_val_zero, add_zero, Fin.zero_eta, cons_val_one,
      LinearMap.coe_toContinuousLinearMap', toLin'_apply, mulVec, dotProduct, of_apply,
      cons_val', cons_val_fin_one, Fin.sum_univ_three, zero_mul]
    ring
  · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, diseaseFreeState_def, Fin.isValue,
      Pi.add_apply, cons_val, zero_add, cons_val_zero, add_zero, Fin.mk_one, cons_val_one,
      LinearMap.coe_toContinuousLinearMap', toLin'_apply, mulVec, dotProduct, of_apply,
      cons_val', cons_val_fin_one, Fin.sum_univ_three, zero_mul]
  · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, diseaseFreeState_def, Fin.isValue,
      Pi.add_apply, cons_val, zero_add, cons_val_zero, add_zero, Fin.reduceFinMk,
      cons_val_one, LinearMap.coe_toContinuousLinearMap', toLin'_apply, mulVec, dotProduct,
      of_apply, cons_val', cons_val_fin_one, Fin.sum_univ_three, zero_mul]

/-- **The new-infection matrix is the Jacobian of the new-infection rates.** For parameters as in
the model, with the transmission rate $\beta$, the relative infectiousness $n$ of carriers and the
disease-free state $E_0$ with susceptible level $S_0$, the map sending $z = (z_A, z_M, z_C)$ to the
rates $\mathcal F = ((\beta M + n \beta C) S, 0, 0)$ of new infections at the state
$(S, A, M, C, R, V) = E_0 + (0, z_A, z_M, z_C, 0, 0)$ has derivative at $z = 0$ the linear map given
by the new-infection matrix

$$F = \begin{pmatrix} 0 & \beta S_0 & n \beta S_0 \\ 0 & 0 & 0 \\ 0 & 0 & 0 \end{pmatrix}.$$

Source: derived here. -/
theorem hasFDerivAt_newInfections :
    HasFDerivAt
      (fun z : Fin 3 → ℝ => newInfections p (diseaseFreeState p + ![0, z 0, z 1, z 2, 0, 0]))
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (newInfectionMatrix p))) 0 := by
  rw [newInfections_comp]
  exact ContinuousLinearMap.hasFDerivAt _

/-- **The transition matrix is the Jacobian of the other transfers.** For parameters as in the
model, with the natural and disease-induced mortalities $\mu_1$ and $\mu_2$, the transfer rates
$\gamma$, $a$, $m$ and $e$, the recruitment $\delta$, the rate $d$ of births without successful
vaccination and the infected rate $r$ of mothers, and the disease-free state $E_0$, the map sending
$z = (z_A, z_M, z_C)$ to the other transfers

$$\mathcal V = \big((\mu_1 + \gamma) A,\ (\mu_1 + \mu_2 + a + m - r \delta d) M - \gamma A,\
(e + \mu_1) C - a M\big)$$

at the state $(S, A, M, C, R, V) = E_0 + (0, z_A, z_M, z_C, 0, 0)$ has derivative at $z = 0$ the
linear map given by the transition matrix

$$V = \begin{pmatrix} \mu_1 + \gamma & 0 & 0 \\ -\gamma & \mu_1 + \mu_2 + a + m - r \delta d & 0 \\
0 & -a & e + \mu_1 \end{pmatrix}.$$

Source: derived here. -/
theorem hasFDerivAt_transfers :
    HasFDerivAt
      (fun z : Fin 3 → ℝ => transfers p (diseaseFreeState p + ![0, z 0, z 1, z 2, 0, 0]))
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (transitionMatrix p))) 0 := by
  have : (fun z : Fin 3 → ℝ => transfers p (diseaseFreeState p + ![0, z 0, z 1, z 2, 0, 0])) =
      ⇑(LinearMap.toContinuousLinearMap (Matrix.toLin' (transitionMatrix p))) := by
    funext z i
    rw [transfers_def, transitionMatrix_def]
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, diseaseFreeState_def]
  rw [this]
  exact ContinuousLinearMap.hasFDerivAt _

/-- **The new-infection matrix is nonnegative.** For parameters as in the model, all nonnegative
with natural mortality $\mu_1 > 0$, every entry of the new-infection matrix is nonnegative: its
entries are $0$ except $\beta S_0$ and $n \beta S_0$ in its first row, with the transmission rate
$\beta$, the relative infectiousness $n$ of carriers and the susceptible level $S_0 \ge 0$ of the
disease-free state.

Source: derived here. -/
theorem newInfectionMatrix_nonneg (i j : Fin 3) : 0 ≤ newInfectionMatrix p i j := by
  have hS := diseaseFreeState_zero_nonneg p
  have := p.β_nonneg
  have := p.n_nonneg
  rw [newInfectionMatrix_def]
  fin_cases i <;> fin_cases j <;> simp [mul_nonneg, hS, p.β_nonneg, p.n_nonneg]

variable {p}

/-- **The transition matrix is a nonsingular M-matrix.** For parameters as in the model, all
nonnegative with $\mu_1 > 0$, with the natural and disease-induced mortalities $\mu_1$ and $\mu_2$,
the transfer rates $\gamma$, $a$, $m$ and $e$, the recruitment $\delta$, the rate $d$ of births
without successful vaccination and the infected rate $r$ of mothers, suppose that
$\mu_1 + \mu_2 + a + m > r \delta d$. Then the transition matrix

$$V = \begin{pmatrix} \mu_1 + \gamma & 0 & 0 \\ -\gamma & \mu_1 + \mu_2 + a + m - r \delta d & 0 \\
0 & -a & e + \mu_1 \end{pmatrix}$$

is a nonsingular M-matrix: its off-diagonal entries are nonpositive and each of its complex
eigenvalues has positive real part.

Source: derived here. -/
theorem transitionMatrix_isNonsingularMMatrix (hq : p.r * p.δ * p.d < p.μ₁ + p.μ₂ + p.a + p.m) :
    (transitionMatrix p).IsNonsingularMMatrix := by
  have hγ := p.γ_nonneg
  have ha := p.a_nonneg
  have hμ := p.μ₁_pos
  have he := p.e_nonneg
  refine ⟨fun i j hij => ?_, fun z hz => ?_⟩
  · rw [transitionMatrix_def]
    fin_cases i <;> fin_cases j
    exacts [absurd rfl hij, le_rfl, le_rfl, neg_nonpos.2 hγ, absurd rfl hij, le_rfl, le_rfl,
      neg_nonpos.2 ha, absurd rfl hij]
  · -- the eigenvalues of the lower-triangular `-V` are its diagonal entries
    rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at hz
    have key : (z + (p.μ₁ + p.γ : ℝ)) * (z + (p.μ₁ + p.μ₂ + p.a + p.m - p.r * p.δ * p.d : ℝ)) *
        (z + (p.e + p.μ₁ : ℝ)) = 0 := by
      rw [← hz, Matrix.det_fin_three, transitionMatrix_def]
      simp [Matrix.algebraMap_matrix_apply]
      ring
    have hre : ∀ s : ℝ, 0 < s → z + s = 0 → z.re < 0 := fun s hs h => by
      have h' := congrArg Complex.re h
      simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at h'
      linarith
    rcases mul_eq_zero.1 key with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact hre _ (by linarith) h
      · exact hre _ (by linarith) h
    · exact hre _ (by linarith) h

private theorem transitionMatrix_inv (hq : p.r * p.δ * p.d < p.μ₁ + p.μ₂ + p.a + p.m) :
    (transitionMatrix p)⁻¹ =
      !![(p.μ₁ + p.γ)⁻¹, 0, 0;
        p.γ / ((p.μ₁ + p.γ) * (p.μ₁ + p.μ₂ + p.a + p.m - p.r * p.δ * p.d)),
          (p.μ₁ + p.μ₂ + p.a + p.m - p.r * p.δ * p.d)⁻¹, 0;
        p.a * p.γ / ((p.μ₁ + p.γ) * (p.μ₁ + p.μ₂ + p.a + p.m - p.r * p.δ * p.d) * (p.e + p.μ₁)),
          p.a / ((p.μ₁ + p.μ₂ + p.a + p.m - p.r * p.δ * p.d) * (p.e + p.μ₁)), (p.e + p.μ₁)⁻¹] := by
  have h₁ : p.μ₁ + p.γ ≠ 0 := by linarith [p.μ₁_pos, p.γ_nonneg]
  have h₂ : p.μ₁ + p.μ₂ + p.a + p.m - p.r * p.δ * p.d ≠ 0 := by linarith
  have h₃ : p.e + p.μ₁ ≠ 0 := by linarith [p.μ₁_pos, p.e_nonneg]
  refine Matrix.inv_eq_right_inv ?_
  rw [transitionMatrix_def, Matrix.mul_fin_three, Matrix.one_fin_three]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> ring

/-- **Next-generation reproduction number of the hepatitis B model with vaccination and
carriers.** For parameters as in the model (the recruitment $\delta$, the rate $d$ of births
without successful vaccination, the infected rate $r$ of mothers, the vaccination rate $k$, the
waning rate $w$ of vaccine immunity, the relative infectiousness $n$ of carriers, the natural
mortality $\mu_1 > 0$, the disease-induced mortality $\mu_2$, the transmission rate $\beta$ and
the transfer rates $\gamma$, $a$, $m$ and $e$, all nonnegative), let
$S_0 = \delta (w + d \mu_1) / (\mu_1 (w + k + \mu_1))$ be the susceptible level of the
disease-free state. In the classes $A$, $M$ and $C$ of acutely infected, latent and carrier
individuals, with $S$ susceptible individuals, split the model's right-hand sides into the rates
$\mathcal F = ((\beta M + n \beta C) S, 0, 0)$ of new infections and the other transfers
$\mathcal V = ((\mu_1 + \gamma) A, (\mu_1 + \mu_2 + a + m - r \delta d) M - \gamma A,
(e + \mu_1) C - a M)$, and let $F$ and $V$ be their Jacobians in $(A, M, C)$ at the disease-free
state:

$$F = \begin{pmatrix} 0 & \beta S_0 & n \beta S_0 \\ 0 & 0 & 0 \\ 0 & 0 & 0 \end{pmatrix},
\qquad V = \begin{pmatrix} \mu_1 + \gamma & 0 & 0 \\ -\gamma &
\mu_1 + \mu_2 + a + m - r \delta d & 0 \\ 0 & -a & e + \mu_1 \end{pmatrix}.$$

If $\mu_1 + \mu_2 + a + m > r \delta d$, then the basic reproduction number, the spectral radius
$\rho(F V^{-1})$ of the next-generation matrix, is

$$\mathcal R_0 = \frac{\delta \beta \gamma (\mu_1 + e + n a)(w + d \mu_1)}{\mu_1 (\mu_1 + \gamma)
(\mu_1 + e)(w + k + \mu_1)(\mu_1 + \mu_2 + a + m - r \delta d)}.$$

Source: as stated on the repository page `graph/roadmap/Biology/epidemiology/`
`treatment-resistance-and-immune-escape/within-host-viral-dynamics/`
`within-host-and-pathogen-specific-models/hepatitis-b-transmission-models/`
`reproduction-number-of-a-hepatitis-b-model-with-vaccination-and-carriers.md`, which credits
[M. Boukhobza, A. Debbouche, L. Shangerganesh and D. F. M. Torres, *Modeling the
dynamics of the Hepatitis B virus via a variable-order discrete system* (Section 4 ($\mathcal R_0$
by the next-generation matrix; its Theorem 4.1, local stability of the disease-free equilibrium,
is not used here))][boukhobza2024modeling] (not read; unverified). -/
theorem R0_eq (hq : p.r * p.δ * p.d < p.μ₁ + p.μ₂ + p.a + p.m) :
    NextGenerationMatrix.R0 (newInfectionMatrix p) (transitionMatrix p) =
      p.δ * p.β * p.γ * (p.μ₁ + p.e + p.n * p.a) * (p.w + p.d * p.μ₁) /
        (p.μ₁ * (p.μ₁ + p.γ) * (p.μ₁ + p.e) * (p.w + p.k + p.μ₁) *
          (p.μ₁ + p.μ₂ + p.a + p.m - p.r * p.δ * p.d)) := by
  have hμ := p.μ₁_pos
  have hγ := p.γ_nonneg
  have he := p.e_nonneg
  have hδ := p.δ_nonneg
  have hβ := p.β_nonneg
  have hn := p.n_nonneg
  have ha := p.a_nonneg
  have hw := p.w_nonneg
  have hd := p.d_nonneg
  have hk := p.k_nonneg
  have hq' : 0 < p.μ₁ + p.μ₂ + p.a + p.m - p.r * p.δ * p.d := by linarith
  set q := p.μ₁ + p.μ₂ + p.a + p.m - p.r * p.δ * p.d with hqdef
  set S₀ := diseaseFreeState p 0 with hS₀
  have hS₀' : S₀ = p.δ * (p.w + p.d * p.μ₁) / (p.μ₁ * (p.w + p.k + p.μ₁)) := by
    rw [hS₀, diseaseFreeState_def]
    simp
  set R := p.δ * p.β * p.γ * (p.μ₁ + p.e + p.n * p.a) * (p.w + p.d * p.μ₁) /
    (p.μ₁ * (p.μ₁ + p.γ) * (p.μ₁ + p.e) * (p.w + p.k + p.μ₁) * q) with hR
  have h₁ : p.μ₁ + p.γ ≠ 0 := by linarith
  have h₃ : p.e + p.μ₁ ≠ 0 := by linarith
  have hD : p.w + p.k + p.μ₁ ≠ 0 := by linarith
  set u := p.β * S₀ * q⁻¹ + p.n * p.β * S₀ * (p.a / (q * (p.e + p.μ₁)))
  set v := p.n * p.β * S₀ * (p.e + p.μ₁)⁻¹
  have h00 : p.β * S₀ * (p.γ / ((p.μ₁ + p.γ) * q)) +
      p.n * p.β * S₀ * (p.a * p.γ / ((p.μ₁ + p.γ) * q * (p.e + p.μ₁))) = R := by
    rw [hR, hS₀']
    field_simp
    ring
  have hK : newInfectionMatrix p * (transitionMatrix p)⁻¹ = !![R, u, v; 0, 0, 0; 0, 0, 0] := by
    rw [transitionMatrix_inv hq, newInfectionMatrix_def, ← hS₀, ← hqdef, Matrix.mul_fin_three]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h00, u, v]
  have hR0 : 0 ≤ R := by
    rw [hR]
    positivity
  have hs : spectrum ℂ ((!![R, u, v; 0, 0, 0; 0, 0, 0] : Matrix (Fin 3) (Fin 3) ℝ).map
      (algebraMap ℝ ℂ)) = {(R : ℂ), 0} := by
    ext z
    rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
      Matrix.det_fin_three]
    simp [Matrix.algebraMap_matrix_apply, mul_eq_zero, sub_eq_zero]
  rw [NextGenerationMatrix.R0, hK, spectralRadius, quasispectrum_eq_spectrum_union_zero, hs,
    Set.union_singleton, Set.insert_eq_of_mem (by simp), iSup_insert, iSup_singleton]
  simp [abs_of_nonneg hR0]

end Domains.Biology.Epidemiology.HepatitisBVaccinationCarriers

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.LocalExponentialStability
public import MathlibExt.LinearAlgebra.Matrix.MMatrix
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import MathlibExt.Analysis.ODE.LinearizedStability
import MathlibExt.Analysis.ODE.LinearizedStabilityExistence
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Tactic.ComputeDegree

/-!
# A five-compartment model of tumour angiogenesis

Yang models the concentrations $C$ of normal cells, $E$ of pre-existing vascular (epithelial)
cells, $T$ of cancer cells, $P$ of pre-angiogenesis (sprout) cells and $A$ of angiogenesis cells
by the system

$$\begin{aligned}
\dot C &= \alpha_1 C (1 - C/k_1) - \beta_1 C T - \mu_1 C, &
\dot E &= \alpha_2 E (1 - E/k_2) - \gamma E T - \mu_2 E,\\
\dot T &= \alpha_3 A T (1 - T/k_3) - \beta_2 C T - \mu_3 T, &
\dot P &= \gamma E T - (\delta + \mu_4) P,\\
\dot A &= \delta P + \varepsilon T A (1 - A/k_4) - \mu_5 A,
\end{aligned}$$

with positive parameters: intrinsic growth rates $\alpha_1, \alpha_2, \alpha_3, \varepsilon$,
mortality rates $\mu_1, \dots, \mu_5$, carrying capacities $k_1, \dots, k_4$, the transfer rate
$\delta$ from pre-angiogenesis to angiogenesis cells, the sprouting rate $\gamma$, and the rates
$\beta_1$ and $\beta_2$ of inhibition of normal cells by cancer cells and of cancer cells by normal
cells. This module gives the cancer-free equilibrium $Q_0 = (C_0, E_0, 0, 0, 0)$, with
$C_0 = k_1(\alpha_1 - \mu_1)/\alpha_1$ and $E_0 = k_2(\alpha_2 - \mu_2)/\alpha_2$, and every
equilibrium with all five coordinates positive, and proves that $Q_0$ is locally asymptotically
stable when $\alpha_1 > \mu_1$ and $\alpha_2 > \mu_2$.

## Main definitions

* `Params`: the seventeen positive parameters.
* `Params.field`: the vector field, on states $(C, E, T, P, A)$.
* `Params.cancerFree`, `Params.cancerFreeJacobian`: the cancer-free equilibrium $Q_0$ and the
  matrix of partial derivatives of the field there.
* `Params.h`, `Params.f`, `Params.g₁`, `Params.g₂`: the polynomials whose equation
  $f(T) = g_1(T) + g_2(T)$ locates the cancer level of a coexistence equilibrium.
* `Params.coexistence`: the state that a cancer level $T$ determines through the equilibrium
  equations of $C$, $E$, $T$ and $P$.

## Main results

* `Params.cancerFree_stability`: for $\alpha_1 > \mu_1$ and $\alpha_2 > \mu_2$, the cancer-free
  equilibrium $Q_0 = (C_0, E_0, 0, 0, 0)$ has $C_0, E_0 > 0$, its Jacobian matrix has the
  eigenvalues $-\mu_5$, $-(\mu_4 + \delta)$, $-(\mu_3 + \beta_2 C_0)$, $-(\alpha_1 - \mu_1)$ and
  $-(\alpha_2 - \mu_2)$, every state near $Q_0$ starts a forward solution, and $Q_0$ is Lyapunov
  stable, attracts every forward solution starting near it, and is locally exponentially stable.
* `Params.coexistence_equilibria`: the polynomial $f - g_1 - g_2$ has degree four, and the
  equilibria with all five coordinates positive are exactly the states `coexistence T` for the
  roots $T$ of $f(T) = g_1(T) + g_2(T)$ with
  $0 < T < \min\{(\alpha_1 - \mu_1)/\beta_1, (\alpha_2 - \mu_2)/\gamma, k_3\}$.

## Implementation notes

* States are vectors `x : Fin 5 → ℝ` with `x 0 = C`, `x 1 = E`, `x 2 = T`, `x 3 = P` and
  `x 4 = A`, normed by the maximum norm; a forward solution is
  `MathlibExt.Analysis.ODE.IsForwardSolution`.
* In the order $(T, C, E, P, A)$ of the variables the Jacobian matrix at $Q_0$ is lower
  triangular, so its characteristic polynomial is the product of the factors $X - J_{ii}$ over its
  diagonal entries. Local asymptotic stability then follows from Lyapunov's indirect method with
  existence of solutions,
  `MathlibExt.Analysis.ODE.LinearizedStability.exists_solution_and_decay_of_contDiffAt`, as the
  field is polynomial.
* The coexistence equilibria come from solving the equilibrium equations of $C$, $E$, $P$ and $T$
  for $C$, $E$, $P$ and $A$ in terms of $T$; the equation of $A$, multiplied by
  $(k_3 - T)^2/(\mu_5 k_3)$, is then $f(T) = g_1(T) + g_2(T)$.
* The source also states that at most two roots satisfy the feasibility constraints, and it
  studies the stability of the coexistence equilibria numerically; neither is stated here.

## References

* H. M. Yang, *Mathematical modeling of solid cancer growth with angiogenesis*, Theoretical
  Biology and Medical Modelling 9 (2012), 2, <https://doi.org/10.1186/1742-4682-9-2>, read on
  PubMed Central (PMC3344686): Methods, system (1) and Table 1; "Steady states", (3)–(7); "Local
  stability analysis", the Jacobian at the trivial equilibrium and its eigenvalues; Appendix A
  ("Non-trivial equilibrium point"), items 2 and 3, the degree of $f - g$ with $g = g_1 + g_2$.
-/

@[expose] public noncomputable section

open Filter Topology Matrix Polynomial
open scoped Polynomial
open MathlibExt.Analysis.ODE

namespace Domains.Biology.CancerGenomics.TumourAngiogenesis

/-- **Parameters of the five-compartment tumour angiogenesis model.** Seventeen positive real
numbers: the intrinsic growth rates $\alpha_1$, $\alpha_2$, $\alpha_3$ and $\varepsilon$ of normal,
epithelial, cancer and angiogenesis cells; the mortality rates $\mu_1, \dots, \mu_5$ of normal,
epithelial, cancer, pre-angiogenesis and angiogenesis cells; the carrying capacities $k_1$, $k_2$,
$k_3$ and $k_4$ of normal, epithelial, cancer and angiogenesis cells; the transfer rate $\delta$
from pre-angiogenesis to angiogenesis cells; the epithelial sprouting rate $\gamma$; and the rates
$\beta_1$ of inhibition of normal cells by cancer cells and $\beta_2$ of inhibition of cancer cells
by normal cells.

Source: H. M. Yang, "Mathematical modeling of solid cancer growth with angiogenesis", Theoretical
Biology and Medical Modelling 9 (2012), 2, https://doi.org/10.1186/1742-4682-9-2, Methods,
Table 1, which lists these parameters of system (1) as rates and carrying capacities; here they
are positive real numbers. -/
structure Params where
  /-- The intrinsic growth rate $\alpha_1$ of normal cells. -/
  α₁ : ℝ
  /-- The intrinsic growth rate $\alpha_2$ of epithelial cells. -/
  α₂ : ℝ
  /-- The intrinsic growth rate $\alpha_3$ of cancer cells. -/
  α₃ : ℝ
  /-- The mortality rate $\mu_1$ of normal cells. -/
  μ₁ : ℝ
  /-- The mortality rate $\mu_2$ of epithelial cells. -/
  μ₂ : ℝ
  /-- The mortality rate $\mu_3$ of cancer cells. -/
  μ₃ : ℝ
  /-- The mortality rate $\mu_4$ of pre-angiogenesis cells. -/
  μ₄ : ℝ
  /-- The mortality rate $\mu_5$ of angiogenesis cells. -/
  μ₅ : ℝ
  /-- The rate $\beta_1$ of inhibition of normal cells by cancer cells. -/
  β₁ : ℝ
  /-- The rate $\beta_2$ of inhibition of cancer cells by normal cells. -/
  β₂ : ℝ
  /-- The epithelial sprouting rate $\gamma$. -/
  γ : ℝ
  /-- The transfer rate $\delta$ from pre-angiogenesis to angiogenesis cells. -/
  δ : ℝ
  /-- The intrinsic growth rate $\varepsilon$ of angiogenesis cells. -/
  ε : ℝ
  /-- The carrying capacity $k_1$ of normal cells. -/
  k₁ : ℝ
  /-- The carrying capacity $k_2$ of epithelial cells. -/
  k₂ : ℝ
  /-- The carrying capacity $k_3$ of cancer cells. -/
  k₃ : ℝ
  /-- The carrying capacity $k_4$ of angiogenesis cells. -/
  k₄ : ℝ
  /-- The growth rate $\alpha_1$ is positive. -/
  α₁_pos : 0 < α₁
  /-- The growth rate $\alpha_2$ is positive. -/
  α₂_pos : 0 < α₂
  /-- The growth rate $\alpha_3$ is positive. -/
  α₃_pos : 0 < α₃
  /-- The mortality rate $\mu_1$ is positive. -/
  μ₁_pos : 0 < μ₁
  /-- The mortality rate $\mu_2$ is positive. -/
  μ₂_pos : 0 < μ₂
  /-- The mortality rate $\mu_3$ is positive. -/
  μ₃_pos : 0 < μ₃
  /-- The mortality rate $\mu_4$ is positive. -/
  μ₄_pos : 0 < μ₄
  /-- The mortality rate $\mu_5$ is positive. -/
  μ₅_pos : 0 < μ₅
  /-- The inhibition rate $\beta_1$ is positive. -/
  β₁_pos : 0 < β₁
  /-- The inhibition rate $\beta_2$ is positive. -/
  β₂_pos : 0 < β₂
  /-- The sprouting rate $\gamma$ is positive. -/
  γ_pos : 0 < γ
  /-- The transfer rate $\delta$ is positive. -/
  δ_pos : 0 < δ
  /-- The growth rate $\varepsilon$ is positive. -/
  ε_pos : 0 < ε
  /-- The carrying capacity $k_1$ is positive. -/
  k₁_pos : 0 < k₁
  /-- The carrying capacity $k_2$ is positive. -/
  k₂_pos : 0 < k₂
  /-- The carrying capacity $k_3$ is positive. -/
  k₃_pos : 0 < k₃
  /-- The carrying capacity $k_4$ is positive. -/
  k₄_pos : 0 < k₄

namespace Params

variable (p : Params)

/-- **Vector field of the five-compartment tumour angiogenesis model.** For seventeen positive
parameters (growth rates $\alpha_1, \alpha_2, \alpha_3, \varepsilon$, mortality rates
$\mu_1, \dots, \mu_5$, carrying capacities $k_1, \dots, k_4$, the transfer rate $\delta$, the
sprouting rate $\gamma$ and the inhibition rates $\beta_1, \beta_2$) and a state
$x = (C, E, T, P, A) \in \mathbb{R}^5$ of concentrations of normal, epithelial, cancer,
pre-angiogenesis and angiogenesis cells, the vector with components

$$\alpha_1 C (1 - C/k_1) - \beta_1 C T - \mu_1 C, \qquad
\alpha_2 E (1 - E/k_2) - \gamma E T - \mu_2 E, \qquad
\alpha_3 A T (1 - T/k_3) - \beta_2 C T - \mu_3 T,$$

$$\gamma E T - (\delta + \mu_4) P, \qquad \delta P + \varepsilon T A (1 - A/k_4) - \mu_5 A .$$

Source: H. M. Yang, "Mathematical modeling of solid cancer growth with angiogenesis", Theoretical
Biology and Medical Modelling 9 (2012), 2, https://doi.org/10.1186/1742-4682-9-2, Methods,
system (1), which is stated there for $t > 0$ and the rates and carrying capacities of Table 1;
here these are positive real numbers. -/
def field (x : Fin 5 → ℝ) : Fin 5 → ℝ :=
  ![p.α₁ * x 0 * (1 - x 0 / p.k₁) - p.β₁ * x 0 * x 2 - p.μ₁ * x 0,
    p.α₂ * x 1 * (1 - x 1 / p.k₂) - p.γ * x 1 * x 2 - p.μ₂ * x 1,
    p.α₃ * x 4 * x 2 * (1 - x 2 / p.k₃) - p.β₂ * x 0 * x 2 - p.μ₃ * x 2,
    p.γ * x 1 * x 2 - (p.δ + p.μ₄) * x 3,
    p.δ * x 3 + p.ε * x 2 * x 4 * (1 - x 4 / p.k₄) - p.μ₅ * x 4]

/-- **Cancer-free equilibrium of the tumour angiogenesis model.** For positive parameters (growth
rates $\alpha_1, \alpha_2$, mortality rates $\mu_1, \mu_2$ and carrying capacities $k_1, k_2$ of
normal and epithelial cells), the state $Q_0 = (C_0, E_0, 0, 0, 0)$ of concentrations
$(C, E, T, P, A)$ of normal, epithelial, cancer, pre-angiogenesis and angiogenesis cells, with
$C_0 = k_1(\alpha_1 - \mu_1)/\alpha_1$ and $E_0 = k_2(\alpha_2 - \mu_2)/\alpha_2$.

Source: H. M. Yang, "Mathematical modeling of solid cancer growth with angiogenesis", Theoretical
Biology and Medical Modelling 9 (2012), 2, https://doi.org/10.1186/1742-4682-9-2, "Steady states",
the trivial equilibrium point and (3), which are stated there for the rates and carrying capacities
of Table 1 (the point existing for $\alpha_1 > \mu_1$ and $\alpha_2 > \mu_2$); here these are
positive real numbers. -/
def cancerFree : Fin 5 → ℝ :=
  ![p.k₁ * (p.α₁ - p.μ₁) / p.α₁, p.k₂ * (p.α₂ - p.μ₂) / p.α₂, 0, 0, 0]

/-- **Jacobian matrix of the tumour angiogenesis model at its cancer-free equilibrium.** For
positive parameters (growth rates $\alpha_1, \alpha_2$, mortality rates $\mu_1, \dots, \mu_5$,
carrying capacities $k_1, k_2$, the transfer rate $\delta$, the sprouting rate $\gamma$ and the
inhibition rates $\beta_1, \beta_2$) and the cancer-free levels
$C_0 = k_1(\alpha_1 - \mu_1)/\alpha_1$ of normal and $E_0 = k_2(\alpha_2 - \mu_2)/\alpha_2$ of
epithelial cells, the $5 \times 5$ matrix, in the order $(C, E, T, P, A)$ of rows and columns, with
diagonal entries $-(\alpha_1 - \mu_1)$, $-(\alpha_2 - \mu_2)$, $-(\mu_3 + \beta_2 C_0)$,
$-(\delta + \mu_4)$ and $-\mu_5$, the entries $-\beta_1 C_0$, $-\gamma E_0$ and $\gamma E_0$ of
column $T$ in the rows $C$, $E$ and $P$, the entry $\delta$ of column $P$ in row $A$, and all other
entries $0$.

Source: H. M. Yang, "Mathematical modeling of solid cancer growth with angiogenesis", Theoretical
Biology and Medical Modelling 9 (2012), 2, https://doi.org/10.1186/1742-4682-9-2, "Local stability
analysis", the Jacobian $\bar J^0$ at the trivial equilibrium point, whose eigenvalues are stated
there for the rates and carrying capacities of Table 1 with $\alpha_1 > \mu_1$ and
$\alpha_2 > \mu_2$; here these are positive real numbers, and the entries of the matrix are derived
here from system (1). -/
def cancerFreeJacobian : Matrix (Fin 5) (Fin 5) ℝ :=
  !![-(p.α₁ - p.μ₁), 0, -(p.β₁ * (p.k₁ * (p.α₁ - p.μ₁) / p.α₁)), 0, 0;
    0, -(p.α₂ - p.μ₂), -(p.γ * (p.k₂ * (p.α₂ - p.μ₂) / p.α₂)), 0, 0;
    0, 0, -(p.μ₃ + p.β₂ * (p.k₁ * (p.α₁ - p.μ₁) / p.α₁)), 0, 0;
    0, 0, p.γ * (p.k₂ * (p.α₂ - p.μ₂) / p.α₂), -(p.δ + p.μ₄), 0;
    0, 0, 0, p.δ, -p.μ₅]

/-- **Linear polynomial of the tumour angiogenesis coexistence equilibria.** For positive
parameters, the polynomial

$$h(T) = \frac{\mu_3}{\alpha_3} + \frac{\beta_2 k_1}{\alpha_3 \alpha_1}(\alpha_1 - \mu_1)
  - \frac{\beta_1 \beta_2 k_1}{\alpha_3 \alpha_1}\,T$$

in the cancer level $T$, where $\alpha_1, \alpha_3$ are the growth rates of normal and cancer
cells, $\mu_1, \mu_3$ their mortality rates, $k_1$ the carrying capacity of normal cells and
$\beta_1, \beta_2$ the rates of inhibition of normal cells by cancer cells and of cancer cells by
normal cells.

Source: H. M. Yang, "Mathematical modeling of solid cancer growth with angiogenesis", Theoretical
Biology and Medical Modelling 9 (2012), 2, https://doi.org/10.1186/1742-4682-9-2, "Steady states",
(4) and (6), where this expression appears in $\bar A$ and in $g_1$ and $g_2$, which are stated
there for the rates and carrying capacities of Table 1; here these are positive real numbers, and
the name $h$ is introduced here. -/
def h : ℝ[X] :=
  C (p.μ₃ / p.α₃ + p.β₂ * p.k₁ / (p.α₃ * p.α₁) * (p.α₁ - p.μ₁)) -
    C (p.β₁ * p.β₂ * p.k₁ / (p.α₃ * p.α₁)) * X

/-- **Quartic polynomial of the tumour angiogenesis coexistence equilibria.** For positive
parameters, the polynomial

$$f(T) = \frac{\gamma \delta k_2}{(\mu_4 + \delta)\mu_5 \alpha_2 k_3}
  \bigl[(\alpha_2 - \mu_2) - \gamma T\bigr](k_3 - T)^2\,T$$

in the cancer level $T$, where $\alpha_2$, $\mu_2$ and $k_2$ are the growth rate, mortality rate
and carrying capacity of epithelial cells, $\gamma$ the sprouting rate, $\delta$ the transfer rate
from pre-angiogenesis to angiogenesis cells, $\mu_4$ and $\mu_5$ the mortality rates of
pre-angiogenesis and angiogenesis cells, and $k_3$ the carrying capacity of cancer cells.

Source: H. M. Yang, "Mathematical modeling of solid cancer growth with angiogenesis", Theoretical
Biology and Medical Modelling 9 (2012), 2, https://doi.org/10.1186/1742-4682-9-2, "Steady states",
(6), which is stated there for the rates and carrying capacities of Table 1; here these are positive
real numbers. -/
def f : ℝ[X] :=
  C (p.γ * p.δ * p.k₂ / ((p.μ₄ + p.δ) * p.μ₅ * p.α₂ * p.k₃)) *
    (C (p.α₂ - p.μ₂) - C p.γ * X) * (C p.k₃ - X) ^ 2 * X

/-- **First cubic polynomial of the tumour angiogenesis coexistence equilibria.** For positive
parameters, the polynomial $g_1(T) = (1 - \varepsilon T/\mu_5)(k_3 - T)\,h(T)$ in the cancer level
$T$, where $\varepsilon$ and $\mu_5$ are the growth and mortality rates of angiogenesis cells, $k_3$
the carrying capacity of cancer cells, and

$$h(T) = \frac{\mu_3}{\alpha_3} + \frac{\beta_2 k_1}{\alpha_3 \alpha_1}(\alpha_1 - \mu_1)
  - \frac{\beta_1 \beta_2 k_1}{\alpha_3 \alpha_1}\,T$$

with $\alpha_1, \alpha_3$ the growth rates of normal and cancer cells, $\mu_1, \mu_3$ their
mortality rates, $k_1$ the carrying capacity of normal cells and $\beta_1, \beta_2$ the inhibition
rates.

Source: H. M. Yang, "Mathematical modeling of solid cancer growth with angiogenesis", Theoretical
Biology and Medical Modelling 9 (2012), 2, https://doi.org/10.1186/1742-4682-9-2, "Steady states",
(6), which is stated there for the rates and carrying capacities of Table 1; here these are positive
real numbers. -/
def g₁ : ℝ[X] := (1 - C (p.ε / p.μ₅) * X) * (C p.k₃ - X) * p.h

/-- **Second cubic polynomial of the tumour angiogenesis coexistence equilibria.** For positive
parameters, the polynomial $g_2(T) = \frac{\varepsilon k_3}{\mu_5 k_4}\,T\,h(T)^2$ in the cancer
level $T$, where $\varepsilon$, $\mu_5$ and $k_4$ are the growth rate, mortality rate and carrying
capacity of angiogenesis cells, $k_3$ the carrying capacity of cancer cells, and

$$h(T) = \frac{\mu_3}{\alpha_3} + \frac{\beta_2 k_1}{\alpha_3 \alpha_1}(\alpha_1 - \mu_1)
  - \frac{\beta_1 \beta_2 k_1}{\alpha_3 \alpha_1}\,T$$

with $\alpha_1, \alpha_3$ the growth rates of normal and cancer cells, $\mu_1, \mu_3$ their
mortality rates, $k_1$ the carrying capacity of normal cells and $\beta_1, \beta_2$ the inhibition
rates.

Source: H. M. Yang, "Mathematical modeling of solid cancer growth with angiogenesis", Theoretical
Biology and Medical Modelling 9 (2012), 2, https://doi.org/10.1186/1742-4682-9-2, "Steady states",
(6), which is stated there for the rates and carrying capacities of Table 1; here these are positive
real numbers. -/
def g₂ : ℝ[X] := C (p.ε * p.k₃ / (p.μ₅ * p.k₄)) * X * p.h ^ 2

/-- **Tumour angiogenesis state determined by a cancer level.** For positive parameters and a cancer
level $T$, the state $(\bar C, \bar E, T, \bar P, \bar A)$ of concentrations of normal, epithelial,
cancer, pre-angiogenesis and angiogenesis cells with

$$\bar C = \frac{k_1[(\alpha_1 - \mu_1) - \beta_1 T]}{\alpha_1}, \qquad
\bar E = \frac{k_2[(\alpha_2 - \mu_2) - \gamma T]}{\alpha_2}, \qquad
\bar P = \frac{\gamma \bar E T}{\mu_4 + \delta}, \qquad \bar A = \frac{k_3}{k_3 - T}\,h(T),$$

where $\alpha_1, \alpha_2, \alpha_3$ are the growth rates, $\mu_1, \mu_2, \mu_3, \mu_4$ the
mortality rates and $k_1, k_2, k_3$ the carrying capacities of normal, epithelial, cancer and (for
$\mu_4$) pre-angiogenesis cells, $\beta_1, \beta_2$ the inhibition rates, $\gamma$ the sprouting
rate, $\delta$ the transfer rate, and

$$h(T) = \frac{\mu_3}{\alpha_3} + \frac{\beta_2 k_1}{\alpha_3 \alpha_1}(\alpha_1 - \mu_1)
  - \frac{\beta_1 \beta_2 k_1}{\alpha_3 \alpha_1}\,T .$$

At $T = k_3$ the quotient defining $\bar A$ is $0$, by the convention $x / 0 = 0$.

Source: H. M. Yang, "Mathematical modeling of solid cancer growth with angiogenesis", Theoretical
Biology and Medical Modelling 9 (2012), 2, https://doi.org/10.1186/1742-4682-9-2, "Steady states",
(4), the coordinates of the non-trivial equilibrium point, which are stated there for $T$ the
positive solution of (5); here $T$ is any real number. -/
def coexistence (T : ℝ) : Fin 5 → ℝ :=
  ![p.k₁ * ((p.α₁ - p.μ₁) - p.β₁ * T) / p.α₁,
    p.k₂ * ((p.α₂ - p.μ₂) - p.γ * T) / p.α₂,
    T,
    p.γ * (p.k₂ * ((p.α₂ - p.μ₂) - p.γ * T) / p.α₂) * T / (p.μ₄ + p.δ),
    p.k₃ / (p.k₃ - T) * p.h.eval T]

/-! ### The cancer-free equilibrium -/

private theorem field_cancerFree : p.field p.cancerFree = 0 := by
  have := p.α₁_pos.ne'
  have := p.α₂_pos.ne'
  have := p.k₁_pos.ne'
  have := p.k₂_pos.ne'
  funext i
  fin_cases i <;> simp [field, cancerFree] <;> field_simp <;> ring

private theorem contDiffAt_field (x : Fin 5 → ℝ) : ContDiffAt ℝ 1 p.field x := by
  refine contDiffAt_pi.2 fun i => ?_
  fin_cases i
  · simp only [field, Fin.isValue, Fin.zero_eta, cons_val_zero]
    fun_prop
  · simp only [field, Fin.isValue, Fin.mk_one, cons_val_one, cons_val_zero]
    fun_prop
  · simp only [field, Fin.isValue, Fin.reduceFinMk, cons_val]
    fun_prop
  · simp only [field, Fin.isValue, Fin.reduceFinMk, cons_val]
    fun_prop
  · simp only [field, Fin.isValue, Fin.reduceFinMk, cons_val]
    fun_prop

private theorem hasFDerivAt_field_cancerFree :
    HasFDerivAt p.field (LinearMap.toContinuousLinearMap (Matrix.toLin' p.cancerFreeJacobian))
      p.cancerFree := by
  have hα₁ := p.α₁_pos.ne'
  have hα₂ := p.α₂_pos.ne'
  have hk₁ := p.k₁_pos.ne'
  have hk₂ := p.k₂_pos.ne'
  have hπ (i : Fin 5) : HasFDerivAt (fun z : Fin 5 → ℝ => z i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) i) p.cancerFree :=
    hasFDerivAt_apply i _
  rw [hasFDerivAt_pi']
  intro i
  fin_cases i
  · have hd := (((hπ 0).const_mul p.α₁).fun_mul (((hπ 0).const_mul p.k₁⁻¹).const_sub 1)).fun_sub
      (((hπ 0).const_mul p.β₁).fun_mul (hπ 2)) |>.fun_sub ((hπ 0).const_mul p.μ₁)
    refine HasFDerivAt.congr_of_eventuallyEq (hd.congr_fderiv ?_)
      (Eventually.of_forall fun z => ?_)
    · ext v
      simp [cancerFreeJacobian, cancerFree, dotProduct, Fin.sum_univ_five]
      field_simp
      ring
    · simp [field, div_eq_inv_mul]
  · have hd := (((hπ 1).const_mul p.α₂).fun_mul (((hπ 1).const_mul p.k₂⁻¹).const_sub 1)).fun_sub
      (((hπ 1).const_mul p.γ).fun_mul (hπ 2)) |>.fun_sub ((hπ 1).const_mul p.μ₂)
    refine HasFDerivAt.congr_of_eventuallyEq (hd.congr_fderiv ?_)
      (Eventually.of_forall fun z => ?_)
    · ext v
      simp [cancerFreeJacobian, cancerFree, dotProduct, Fin.sum_univ_five]
      field_simp
      ring
    · simp [field, div_eq_inv_mul]
  · have hd := ((((hπ 4).const_mul p.α₃).fun_mul (hπ 2)).fun_mul
      (((hπ 2).const_mul p.k₃⁻¹).const_sub 1)).fun_sub
      (((hπ 0).const_mul p.β₂).fun_mul (hπ 2)) |>.fun_sub ((hπ 2).const_mul p.μ₃)
    refine HasFDerivAt.congr_of_eventuallyEq (hd.congr_fderiv ?_)
      (Eventually.of_forall fun z => ?_)
    · ext v
      simp [cancerFreeJacobian, cancerFree, dotProduct, Fin.sum_univ_five]
      ring
    · simp [field, div_eq_inv_mul]
  · have hd := (((hπ 1).const_mul p.γ).fun_mul (hπ 2)).fun_sub ((hπ 3).const_mul (p.δ + p.μ₄))
    refine HasFDerivAt.congr_of_eventuallyEq (hd.congr_fderiv ?_)
      (Eventually.of_forall fun z => ?_)
    · ext v
      simp [cancerFreeJacobian, cancerFree, dotProduct, Fin.sum_univ_five]
      ring
    · simp [field]
  · have hd := (((hπ 3).const_mul p.δ).fun_add ((((hπ 2).const_mul p.ε).fun_mul (hπ 4)).fun_mul
      (((hπ 4).const_mul p.k₄⁻¹).const_sub 1))).fun_sub ((hπ 4).const_mul p.μ₅)
    refine HasFDerivAt.congr_of_eventuallyEq (hd.congr_fderiv ?_)
      (Eventually.of_forall fun z => ?_)
    · ext v
      simp [cancerFreeJacobian, cancerFree, dotProduct, Fin.sum_univ_five]
      ring
    · simp [field, div_eq_inv_mul]

/-- The order $(T, C, E, P, A)$ of the variables. -/
private def perm : Fin 5 ≃ Fin 5 :=
  ⟨![2, 0, 1, 3, 4], ![1, 2, 0, 3, 4], by decide, by decide⟩

private theorem isLowerTriangular_reorder :
    (p.cancerFreeJacobian.submatrix perm perm).IsLowerTriangular := by
  intro i j hij
  simp only [OrderDual.toDual_lt_toDual] at hij
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd hij (by decide)
    | simp [cancerFreeJacobian, perm]

private theorem charpoly_cancerFreeJacobian :
    p.cancerFreeJacobian.charpoly =
      (X + C p.μ₅) * (X + C (p.μ₄ + p.δ)) *
        (X + C (p.μ₃ + p.β₂ * (p.k₁ * (p.α₁ - p.μ₁) / p.α₁))) * (X + C (p.α₁ - p.μ₁)) *
        (X + C (p.α₂ - p.μ₂)) := by
  rw [← Matrix.charpoly_reindex perm.symm, Matrix.reindex_apply, Equiv.symm_symm,
    Matrix.charpoly, Matrix.det_of_isLowerTriangular _ (p.isLowerTriangular_reorder).charmatrix,
    Fin.prod_univ_five]
  simp only [Matrix.charmatrix_apply_eq, Matrix.submatrix_apply]
  have d0 : p.cancerFreeJacobian (perm 0) (perm 0) =
      -(p.μ₃ + p.β₂ * (p.k₁ * (p.α₁ - p.μ₁) / p.α₁)) := rfl
  have d1 : p.cancerFreeJacobian (perm 1) (perm 1) = -(p.α₁ - p.μ₁) := rfl
  have d2 : p.cancerFreeJacobian (perm 2) (perm 2) = -(p.α₂ - p.μ₂) := rfl
  have d3 : p.cancerFreeJacobian (perm 3) (perm 3) = -(p.δ + p.μ₄) := rfl
  have d4 : p.cancerFreeJacobian (perm 4) (perm 4) = -p.μ₅ := rfl
  rw [d0, d1, d2, d3, d4]
  simp only [map_neg, sub_neg_eq_add, map_add]
  ring

private theorem isHurwitz_of_charpoly {J : Matrix (Fin 5) (Fin 5) ℝ} {a b c d e : ℝ}
    (hJ : J.charpoly = (X + C a) * (X + C b) * (X + C c) * (X + C d) * (X + C e))
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e) : J.IsHurwitz := by
  intro μ hμ
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_map, hJ] at hμ
  simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_X, Polynomial.map_C,
    Polynomial.IsRoot, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_C, mul_eq_zero] at hμ
  rcases hμ with ((((h | h) | h) | h) | h) <;>
    · rw [add_eq_zero_iff_eq_neg] at h
      subst h
      simp only [Complex.neg_re, Complex.ofReal_re, Complex.coe_algebraMap]
      linarith

/-- **Local asymptotic stability of the cancer-free tumour angiogenesis equilibrium.** For seventeen
positive parameters (growth rates $\alpha_1, \alpha_2, \alpha_3, \varepsilon$, mortality rates
$\mu_1, \dots, \mu_5$, carrying capacities $k_1, \dots, k_4$, the transfer rate $\delta$, the
sprouting rate $\gamma$ and the inhibition rates $\beta_1, \beta_2$), consider the system
$\dot x = F(x)$ for the state $x = (C, E, T, P, A) \in \mathbb{R}^5$ (coordinates of any sign) of
concentrations of normal, epithelial, cancer, pre-angiogenesis and angiogenesis cells, with

$$\begin{aligned}
\dot C &= \alpha_1 C (1 - C/k_1) - \beta_1 C T - \mu_1 C, &
\dot E &= \alpha_2 E (1 - E/k_2) - \gamma E T - \mu_2 E,\\
\dot T &= \alpha_3 A T (1 - T/k_3) - \beta_2 C T - \mu_3 T, &
\dot P &= \gamma E T - (\delta + \mu_4) P,\\
\dot A &= \delta P + \varepsilon T A (1 - A/k_4) - \mu_5 A .
\end{aligned}$$

Suppose $\alpha_1 > \mu_1$ and $\alpha_2 > \mu_2$, and let $C_0 = k_1(\alpha_1 - \mu_1)/\alpha_1$,
$E_0 = k_2(\alpha_2 - \mu_2)/\alpha_2$ and $Q_0 = (C_0, E_0, 0, 0, 0)$. Then:

* $C_0 > 0$, $E_0 > 0$ and $F(Q_0) = 0$;
* $F$ is differentiable at $Q_0$, and its Jacobian matrix $J$ there, in the order $(C, E, T, P, A)$
  of rows and columns, with diagonal entries $-(\alpha_1 - \mu_1)$, $-(\alpha_2 - \mu_2)$,
  $-(\mu_3 + \beta_2 C_0)$, $-(\delta + \mu_4)$ and $-\mu_5$, the entries $-\beta_1 C_0$,
  $-\gamma E_0$ and $\gamma E_0$ of column $T$ in the rows $C$, $E$ and $P$, the entry $\delta$ of
  column $P$ in row $A$, and all other entries $0$, has as characteristic polynomial the product of
  $X + \mu_5$, $X + \mu_4 + \delta$, $X + \mu_3 + \beta_2 C_0$, $X + \alpha_1 - \mu_1$ and
  $X + \alpha_2 - \mu_2$, whose roots $-\mu_5$, $-(\mu_4 + \delta)$, $-(\mu_3 + \beta_2 C_0)$,
  $-(\alpha_1 - \mu_1)$ and $-(\alpha_2 - \mu_2)$ are the eigenvalues of $J$;
* $J$ is Hurwitz: every eigenvalue of $J$ has negative real part;
* there is $r > 0$ such that every state $x_0$ with $\|x_0 - Q_0\| < r$ is the initial state of a
  forward solution, a curve $x$ with $x(0) = x_0$ and derivative $F(x(t))$ at every time $t \ge 0$;
* $Q_0$ is Lyapunov stable (for every $\eta > 0$ there is $r > 0$ such that every forward
  solution with $\|x(0) - Q_0\| < r$ satisfies $\|x(t) - Q_0\| < \eta$ for all $t \ge 0$),
  every forward solution that starts within some distance $r > 0$ of $Q_0$ converges to $Q_0$, and
  $Q_0$ is locally exponentially stable: there are $r, M, \kappa > 0$ with
  $\|x(t) - Q_0\| \le M e^{-\kappa t}\|x(0) - Q_0\|$ for every forward solution with
  $\|x(0) - Q_0\| < r$ and every $t \ge 0$.

Distances use the maximum norm on $\mathbb{R}^5$.

Source: H. M. Yang, "Mathematical modeling of solid cancer growth with angiogenesis", Theoretical
Biology and Medical Modelling 9 (2012), 2, https://doi.org/10.1186/1742-4682-9-2, "Steady states",
(3), and "Local stability analysis", the characteristic equation $\det(\bar J - \lambda I) = 0$, its
roots at the trivial equilibrium point and the point's local asymptotic stability, which are stated
there for the rates and carrying capacities of Table 1 with $\alpha_1 > \mu_1$ and
$\alpha_2 > \mu_2$; here these are positive real numbers with $\alpha_1 > \mu_1$ and
$\alpha_2 > \mu_2$, and the existence of nearby forward solutions, the exponential estimate and the
proofs are derived here, by Lyapunov's indirect method. -/
theorem cancerFree_stability (h₁ : p.μ₁ < p.α₁) (h₂ : p.μ₂ < p.α₂) :
    0 < p.cancerFree 0 ∧ 0 < p.cancerFree 1 ∧ p.field p.cancerFree = 0 ∧
      HasFDerivAt p.field
        (LinearMap.toContinuousLinearMap (Matrix.toLin' p.cancerFreeJacobian)) p.cancerFree ∧
      p.cancerFreeJacobian.charpoly =
        (X + C p.μ₅) * (X + C (p.μ₄ + p.δ)) * (X + C (p.μ₃ + p.β₂ * p.cancerFree 0)) *
          (X + C (p.α₁ - p.μ₁)) * (X + C (p.α₂ - p.μ₂)) ∧
      p.cancerFreeJacobian.IsHurwitz ∧
      (∃ r > 0, ∀ x₀ : Fin 5 → ℝ, ‖x₀ - p.cancerFree‖ < r →
        ∃ x : ℝ → Fin 5 → ℝ, x 0 = x₀ ∧ IsForwardSolution p.field x) ∧
      IsLyapunovStable p.field p.cancerFree ∧
      (∃ r > 0, ∀ x : ℝ → Fin 5 → ℝ, IsForwardSolution p.field x →
        ‖x 0 - p.cancerFree‖ < r → Tendsto x atTop (𝓝 p.cancerFree)) ∧
      IsLocallyExponentiallyStable p.field p.cancerFree := by
  have hC₀ : 0 < p.k₁ * (p.α₁ - p.μ₁) / p.α₁ :=
    div_pos (mul_pos p.k₁_pos (by linarith)) p.α₁_pos
  have hE₀ : 0 < p.k₂ * (p.α₂ - p.μ₂) / p.α₂ :=
    div_pos (mul_pos p.k₂_pos (by linarith)) p.α₂_pos
  have hchar := p.charpoly_cancerFreeJacobian
  have hH : p.cancerFreeJacobian.IsHurwitz :=
    isHurwitz_of_charpoly hchar p.μ₅_pos (by linarith [p.μ₄_pos, p.δ_pos])
      (by nlinarith [p.μ₃_pos, p.β₂_pos]) (by linarith) (by linarith)
  have h0 := p.field_cancerFree
  have hJ := p.hasFDerivAt_field_cancerFree
  have hexp : IsLocallyExponentiallyStable p.field p.cancerFree :=
    MathlibExt.Analysis.ODE.LinearizedStability.globalSolution_decay_of_hasFDerivAt h0 hJ hH
  obtain ⟨δ, _M, _κ, hδ, -, -, hex⟩ :=
    MathlibExt.Analysis.ODE.LinearizedStability.exists_solution_and_decay_of_contDiffAt h0 hJ hH
      (p.contDiffAt_field _)
  refine ⟨by simpa [cancerFree] using hC₀, by simpa [cancerFree] using hE₀, h0, hJ,
    by simpa [cancerFree] using hchar, hH, ⟨δ, hδ, fun x₀ hx₀ => (hex x₀ hx₀).1⟩,
    hexp.isLyapunovStable, ?_, hexp⟩
  obtain ⟨r, M, κ, hr, -, hκ, hdec⟩ := hexp
  refine ⟨r, hr, fun x hx hx0 => ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun t => norm_nonneg _)
    ((eventually_ge_atTop 0).mono fun t ht => hdec x hx hx0 t ht) ?_
  have hlim : Tendsto (fun t : ℝ => Real.exp (-(κ * t))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hκ)
  simpa using (hlim.const_mul M).mul_const ‖x 0 - p.cancerFree‖

/-! ### The coexistence equilibria -/

private theorem eval_h (T : ℝ) :
    p.h.eval T = (p.μ₃ + p.β₂ * (p.k₁ * ((p.α₁ - p.μ₁) - p.β₁ * T) / p.α₁)) / p.α₃ := by
  have := p.α₁_pos.ne'
  have := p.α₃_pos.ne'
  simp only [h, eval_sub, eval_C, eval_mul, eval_X]
  field_simp
  ring

private theorem field_coexistence {T : ℝ} (hT : T ≠ p.k₃) :
    p.field (p.coexistence T) =
      ![0, 0, 0, 0, p.μ₅ * p.k₃ / (p.k₃ - T) ^ 2 *
        (p.f.eval T - p.g₁.eval T - p.g₂.eval T)] := by
  have := p.α₁_pos.ne'
  have := p.α₂_pos.ne'
  have := p.α₃_pos.ne'
  have := p.k₁_pos.ne'
  have := p.k₂_pos.ne'
  have := p.k₃_pos.ne'
  have := p.k₄_pos.ne'
  have := p.μ₅_pos.ne'
  have hμδ : p.μ₄ + p.δ ≠ 0 := by linarith [p.μ₄_pos, p.δ_pos]
  have hkT : p.k₃ - T ≠ 0 := sub_ne_zero.2 (Ne.symm hT)
  funext i
  fin_cases i
  · simp [field, coexistence]
    field_simp
    ring
  · simp [field, coexistence]
    field_simp
    ring
  · simp [field, coexistence, eval_h]
    field_simp
    ring
  · simp [field, coexistence]
    field_simp
    ring
  · simp [field, coexistence, f, g₁, g₂, eval_h]
    field_simp
    ring

private theorem natDegree_f : p.f.natDegree = 4 := by
  have hμδ : p.μ₄ + p.δ ≠ 0 := by linarith [p.μ₄_pos, p.δ_pos]
  unfold f
  compute_degree!
  simp [p.γ_pos.ne', p.δ_pos.ne', p.k₂_pos.ne', hμδ, p.μ₅_pos.ne', p.α₂_pos.ne', p.k₃_pos.ne']

private theorem natDegree_g₁_add_g₂_le : (p.g₁ + p.g₂).natDegree ≤ 3 := by
  refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
  · unfold g₁ h
    compute_degree
  · unfold g₂ h
    compute_degree

private theorem coexistence_pos {T : ℝ} (hT0 : 0 < T) (hT1 : T < (p.α₁ - p.μ₁) / p.β₁)
    (hT2 : T < (p.α₂ - p.μ₂) / p.γ) (hT3 : T < p.k₃) (i : Fin 5) : 0 < p.coexistence T i := by
  have h1 : p.β₁ * T < p.α₁ - p.μ₁ := by
    have := (lt_div_iff₀ p.β₁_pos).1 hT1
    linarith
  have h2 : p.γ * T < p.α₂ - p.μ₂ := by
    have := (lt_div_iff₀ p.γ_pos).1 hT2
    linarith
  have hC : 0 < p.k₁ * ((p.α₁ - p.μ₁) - p.β₁ * T) / p.α₁ :=
    div_pos (mul_pos p.k₁_pos (by linarith)) p.α₁_pos
  have hE : 0 < p.k₂ * ((p.α₂ - p.μ₂) - p.γ * T) / p.α₂ :=
    div_pos (mul_pos p.k₂_pos (by linarith)) p.α₂_pos
  have hh : 0 < p.h.eval T := by
    rw [eval_h]
    exact div_pos (by nlinarith [p.μ₃_pos, p.β₂_pos]) p.α₃_pos
  fin_cases i
  · simpa [coexistence] using hC
  · simpa [coexistence] using hE
  · simpa [coexistence] using hT0
  · have : 0 < p.γ * (p.k₂ * ((p.α₂ - p.μ₂) - p.γ * T) / p.α₂) * T / (p.μ₄ + p.δ) :=
      div_pos (mul_pos (mul_pos p.γ_pos hE) hT0) (by linarith [p.μ₄_pos, p.δ_pos])
    simpa [coexistence] using this
  · have : 0 < p.k₃ / (p.k₃ - T) * p.h.eval T :=
      mul_pos (div_pos p.k₃_pos (by linarith)) hh
    simpa [coexistence] using this

private theorem equilibrium_of_coexistence {T : ℝ} (hT0 : 0 < T)
    (hT1 : T < (p.α₁ - p.μ₁) / p.β₁) (hT2 : T < (p.α₂ - p.μ₂) / p.γ) (hT3 : T < p.k₃)
    (hroot : p.f.eval T = p.g₁.eval T + p.g₂.eval T) :
    p.field (p.coexistence T) = 0 ∧ ∀ i, 0 < p.coexistence T i := by
  refine ⟨?_, p.coexistence_pos hT0 hT1 hT2 hT3⟩
  rw [p.field_coexistence hT3.ne]
  have : p.f.eval T - p.g₁.eval T - p.g₂.eval T = 0 := by linarith
  funext i
  fin_cases i <;> simp [this]

private theorem coexistence_of_equilibrium {x : Fin 5 → ℝ} (hx : p.field x = 0)
    (hpos : ∀ i, 0 < x i) :
    ∃ T, 0 < T ∧ T < (p.α₁ - p.μ₁) / p.β₁ ∧ T < (p.α₂ - p.μ₂) / p.γ ∧ T < p.k₃ ∧
      p.f.eval T = p.g₁.eval T + p.g₂.eval T ∧ x = p.coexistence T := by
  have hα₁ := p.α₁_pos.ne'
  have hα₂ := p.α₂_pos.ne'
  have hα₃ := p.α₃_pos.ne'
  have hk₁ := p.k₁_pos.ne'
  have hk₂ := p.k₂_pos.ne'
  have hk₃ := p.k₃_pos.ne'
  have hμδ : p.μ₄ + p.δ ≠ 0 := by linarith [p.μ₄_pos, p.δ_pos]
  have e0 : p.α₁ * x 0 * (1 - x 0 / p.k₁) - p.β₁ * x 0 * x 2 - p.μ₁ * x 0 = 0 := by
    simpa [field] using congrFun hx 0
  have e1 : p.α₂ * x 1 * (1 - x 1 / p.k₂) - p.γ * x 1 * x 2 - p.μ₂ * x 1 = 0 := by
    simpa [field] using congrFun hx 1
  have e2 : p.α₃ * x 4 * x 2 * (1 - x 2 / p.k₃) - p.β₂ * x 0 * x 2 - p.μ₃ * x 2 = 0 := by
    simpa [field] using congrFun hx 2
  have e3 : p.γ * x 1 * x 2 - (p.δ + p.μ₄) * x 3 = 0 := by
    simpa [field] using congrFun hx 3
  have h0 := hpos 0
  have h1 := hpos 1
  have h2 := hpos 2
  have h4 := hpos 4
  -- The equilibrium equations of `C` and `E` give `C` and `E` in terms of `T`.
  have key0 : x 0 * (p.k₁ * (p.α₁ - p.μ₁ - p.β₁ * x 2) - p.α₁ * x 0) = 0 := by
    have hc : x 0 / p.k₁ * p.k₁ = x 0 := div_mul_cancel₀ _ hk₁
    linear_combination p.k₁ * e0 + p.α₁ * x 0 * hc
  have key1 : x 1 * (p.k₂ * (p.α₂ - p.μ₂ - p.γ * x 2) - p.α₂ * x 1) = 0 := by
    have hc : x 1 / p.k₂ * p.k₂ = x 1 := div_mul_cancel₀ _ hk₂
    linear_combination p.k₂ * e1 + p.α₂ * x 1 * hc
  have hC' : p.k₁ * (p.α₁ - p.μ₁ - p.β₁ * x 2) = p.α₁ * x 0 := by
    rcases mul_eq_zero.1 key0 with h | h
    · exact absurd h h0.ne'
    · linarith
  have hE' : p.k₂ * (p.α₂ - p.μ₂ - p.γ * x 2) = p.α₂ * x 1 := by
    rcases mul_eq_zero.1 key1 with h | h
    · exact absurd h h1.ne'
    · linarith
  have hC : x 0 = p.k₁ * ((p.α₁ - p.μ₁) - p.β₁ * x 2) / p.α₁ := by
    rw [eq_div_iff hα₁]
    linarith
  have hE : x 1 = p.k₂ * ((p.α₂ - p.μ₂) - p.γ * x 2) / p.α₂ := by
    rw [eq_div_iff hα₂]
    linarith
  have hT1 : x 2 < (p.α₁ - p.μ₁) / p.β₁ := by
    rw [lt_div_iff₀ p.β₁_pos]
    nlinarith [p.k₁_pos, p.α₁_pos]
  have hT2 : x 2 < (p.α₂ - p.μ₂) / p.γ := by
    rw [lt_div_iff₀ p.γ_pos]
    nlinarith [p.k₂_pos, p.α₂_pos]
  -- The equilibrium equation of `T` gives `A` in terms of `T`, and `T < k₃`.
  have key2 : x 2 * (p.α₃ * x 4 * (p.k₃ - x 2) - p.k₃ * (p.β₂ * x 0 + p.μ₃)) = 0 := by
    have hc : x 2 / p.k₃ * p.k₃ = x 2 := div_mul_cancel₀ _ hk₃
    linear_combination p.k₃ * e2 + p.α₃ * x 4 * x 2 * hc
  have hA' : p.α₃ * x 4 * (p.k₃ - x 2) = p.k₃ * (p.β₂ * x 0 + p.μ₃) := by
    rcases mul_eq_zero.1 key2 with h | h
    · exact absurd h h2.ne'
    · linarith
  have hT3 : x 2 < p.k₃ := by
    by_contra hle
    push Not at hle
    have hlhs : p.α₃ * x 4 * (p.k₃ - x 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_pos p.α₃_pos h4).le (by linarith)
    have hrhs : 0 < p.k₃ * (p.β₂ * x 0 + p.μ₃) :=
      mul_pos p.k₃_pos (by nlinarith [p.β₂_pos, p.μ₃_pos])
    linarith
  have hkT : p.k₃ - x 2 ≠ 0 := sub_ne_zero.2 (ne_of_gt hT3)
  have hx_eq : x = p.coexistence (x 2) := by
    funext i
    fin_cases i
    · simpa [coexistence] using hC
    · simpa [coexistence] using hE
    · simp [coexistence]
    · have : x 3 = p.γ * (p.k₂ * ((p.α₂ - p.μ₂) - p.γ * x 2) / p.α₂) * x 2 / (p.μ₄ + p.δ) := by
        rw [← hE, eq_div_iff hμδ]
        linarith
      simpa [coexistence] using this
    · have : x 4 = p.k₃ / (p.k₃ - x 2) * p.h.eval (x 2) := by
        rw [eval_h, ← hC]
        field_simp
        linarith
      simpa [coexistence] using this
  refine ⟨x 2, h2, hT1, hT2, hT3, ?_, hx_eq⟩
  have hfx := p.field_coexistence hT3.ne
  rw [← hx_eq, hx] at hfx
  have h5 := congrFun hfx 4
  simp only [Pi.zero_apply, Matrix.cons_val] at h5
  have hfac : p.μ₅ * p.k₃ / (p.k₃ - x 2) ^ 2 ≠ 0 :=
    div_ne_zero (mul_ne_zero p.μ₅_pos.ne' hk₃) (pow_ne_zero 2 hkT)
  have : p.f.eval (x 2) - p.g₁.eval (x 2) - p.g₂.eval (x 2) = 0 := by
    rcases mul_eq_zero.1 h5.symm with h | h
    · exact absurd h hfac
    · exact h
  linarith

/-- **Coexistence equilibria of the five-compartment tumour angiogenesis model.** For seventeen
positive parameters (growth rates $\alpha_1, \alpha_2, \alpha_3, \varepsilon$, mortality rates
$\mu_1, \dots, \mu_5$, carrying capacities $k_1, \dots, k_4$, the transfer rate $\delta$, the
sprouting rate $\gamma$ and the inhibition rates $\beta_1, \beta_2$), consider the system
$\dot x = F(x)$ for the state $x = (C, E, T, P, A) \in \mathbb{R}^5$ of concentrations of normal,
epithelial, cancer, pre-angiogenesis and angiogenesis cells, with

$$\begin{aligned}
\dot C &= \alpha_1 C (1 - C/k_1) - \beta_1 C T - \mu_1 C, &
\dot E &= \alpha_2 E (1 - E/k_2) - \gamma E T - \mu_2 E,\\
\dot T &= \alpha_3 A T (1 - T/k_3) - \beta_2 C T - \mu_3 T, &
\dot P &= \gamma E T - (\delta + \mu_4) P,\\
\dot A &= \delta P + \varepsilon T A (1 - A/k_4) - \mu_5 A .
\end{aligned}$$

Let

$$h(T) = \frac{\mu_3}{\alpha_3} + \frac{\beta_2 k_1}{\alpha_3 \alpha_1}(\alpha_1 - \mu_1)
  - \frac{\beta_1 \beta_2 k_1}{\alpha_3 \alpha_1}\,T, \qquad
f(T) = \frac{\gamma \delta k_2}{(\mu_4 + \delta)\mu_5 \alpha_2 k_3}
  \bigl[(\alpha_2 - \mu_2) - \gamma T\bigr](k_3 - T)^2\,T,$$

$$g_1(T) = \Bigl(1 - \frac{\varepsilon}{\mu_5}T\Bigr)(k_3 - T)\,h(T), \qquad
g_2(T) = \frac{\varepsilon k_3}{\mu_5 k_4}\,T\,h(T)^2,$$

as polynomials in $T$. Then:

* $f - g_1 - g_2$ has degree exactly four;
* the equilibria $\bar x$ of the system with all five coordinates positive are exactly the states
  $\bar x = (\bar C, \bar E, \bar T, \bar P, \bar A)$ with
  $\bar C = k_1[(\alpha_1 - \mu_1) - \beta_1 \bar T]/\alpha_1$,
  $\bar E = k_2[(\alpha_2 - \mu_2) - \gamma \bar T]/\alpha_2$,
  $\bar P = \gamma \bar E \bar T/(\mu_4 + \delta)$ and $\bar A = k_3 h(\bar T)/(k_3 - \bar T)$,
  where $\bar T$ is a root of $f(\bar T) = g_1(\bar T) + g_2(\bar T)$ with
  $0 < \bar T < \min\{(\alpha_1 - \mu_1)/\beta_1,\ (\alpha_2 - \mu_2)/\gamma,\ k_3\}$.

Source: H. M. Yang, "Mathematical modeling of solid cancer growth with angiogenesis", Theoretical
Biology and Medical Modelling 9 (2012), 2, https://doi.org/10.1186/1742-4682-9-2, "Steady states",
(4)–(7), the non-trivial equilibrium point, the degrees of $f$, $g_1$ and $g_2$ and the constraints
for its biological feasibility, and Appendix A ("Non-trivial equilibrium point"), items 2 and 3, the
degree four of $f - g$ with $g = g_1 + g_2$, which are stated there for the rates and carrying
capacities of Table 1 and $\bar T$ the positive solution of (5); here these are positive real
numbers, and the description of every equilibrium with positive coordinates and the proofs are
derived here. -/
theorem coexistence_equilibria :
    (p.f - p.g₁ - p.g₂).natDegree = 4 ∧
      ∀ x : Fin 5 → ℝ, (p.field x = 0 ∧ ∀ i, 0 < x i) ↔
        ∃ T, 0 < T ∧ T < (p.α₁ - p.μ₁) / p.β₁ ∧ T < (p.α₂ - p.μ₂) / p.γ ∧ T < p.k₃ ∧
          p.f.eval T = p.g₁.eval T + p.g₂.eval T ∧ x = p.coexistence T := by
  refine ⟨?_, fun x => ⟨fun ⟨hx, hpos⟩ => ?_, ?_⟩⟩
  · rw [sub_sub, natDegree_sub_eq_left_of_natDegree_lt (by
      rw [natDegree_f]; exact lt_of_le_of_lt p.natDegree_g₁_add_g₂_le (by norm_num)), natDegree_f]
  · exact p.coexistence_of_equilibrium hx hpos
  · rintro ⟨T, hT0, hT1, hT2, hT3, hroot, rfl⟩
    exact p.equilibrium_of_coexistence hT0 hT1 hT2 hT3 hroot

end Params

end Domains.Biology.CancerGenomics.TumourAngiogenesis

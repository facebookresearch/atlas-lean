/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.LinearizedStability
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# A within-host HIV model with homeostatic T-cell proliferation

Pankavich, Neri and Shutt add homeostatic proliferation, stimulated by the virus and saturating
in it, to the standard three-component within-host model of early HIV infection. Healthy CD4+
T-cells $T$, infected cells $I$ and virions $V$ obey

$$T' = \lambda + \frac{\rho}{C + V}TV - kTV - d_T T, \qquad I' = kTV - d_I I, \qquad
V' = pI - d_V V,$$

and rescaling time by $d_T$ and the populations gives the dimensionless system

$$T' = R_0 + \frac{R_m}{1 + \beta V}TV - TV - T, \qquad I' = \alpha_1(TV - I), \qquad
V' = \alpha_2(I - V),$$

with $R_0 = \lambda k p/(d_T d_I d_V)$ the usual within-host basic reproduction number,
$R_m = \rho/(Ck)$ a proliferation reproduction number, $\alpha_1 = d_I/d_T$,
$\alpha_2 = d_V/d_T$ and $\beta = d_T/(Ck)$, all positive.

This module defines the dimensionless system, its candidate equilibria, the Jacobian at the
infected equilibria and the coefficients of the characteristic polynomial there. Which of them
are equilibria, their stability and the Hopf bifurcation are stated in
`WantedExt.Biology.Epidemiology.HomeostaticProliferationHIVWanted`.

## Main definitions

* `Params`: the five positive dimensionless parameters;
* `field`: the right-hand side of the dimensionless system, on `Fin 3 → ℝ` in the order
  $(T, I, V)$;
* `quadA`, `quadB`, `quadC`, `discriminant`, `viralPlus`, `viralMinus`: the quadratic
  $\beta V^2 + bV + c$ the infected equilibria solve, and its roots;
* `uninfected`, `infectedPlus`, `infectedMinus`: the three candidate equilibria;
* `jacobianInfected`: the Jacobian at an infected equilibrium with viral load $\bar V$;
* `charCoeff0`, `charCoeff1`, `charCoeff2`: the coefficients $d_0$, $d_1$, $d_2$ of the
  characteristic polynomial $\eta^3 + d_2\eta^2 + d_1\eta + d_0$ there;
* `hurwitzDet2`: the second Hurwitz determinant $d_1 d_2 - d_0$, whose sign decides the
  stability of $E_i^+$ and whose vanishing locates the Hopf bifurcation.

## References

* S. Pankavich, N. Neri and D. Shutt, "Bistable dynamics and Hopf bifurcation in a refined
  model of early stage HIV infection", *Discrete and Continuous Dynamical Systems - B* 25
  (2020), 2867–2893, <https://doi.org/10.3934/dcdsb.2020044>; read in the preprint
  arXiv:1910.06280 (2019), <https://doi.org/10.48550/arXiv.1910.06280>, whose numbering the
  locators use: Section 2 (the model and its dimensionless
  form), Theorem 3.1 (the steady states), Theorem 4.1 (their local stability), and
  Section 4.1 with Appendix C (the Jacobian, the characteristic polynomial and the Hopf
  bifurcation).
-/

@[expose] public section

namespace Domains.Biology.Epidemiology.HomeostaticProliferationHIV

/-- **The dimensionless parameters of the model.** The basic reproduction number $R_0$, the
proliferation reproduction number $R_m$, the death-rate ratios $\alpha_1 = d_I/d_T$ and
$\alpha_2 = d_V/d_T$ and the saturation parameter $\beta = d_T/(Ck)$, each positive because the
original rates are.

Source: S. Pankavich, N. Neri and D. Shutt, "Bistable dynamics and Hopf bifurcation in a
refined model of early stage HIV infection", *Discrete and Continuous Dynamical Systems - B*
25 (2020), 2867–2893, read in the preprint arXiv:1910.06280, whose numbering is used
here, Section 2.2, Eq. (3CM*) and the
display defining $R_0$, $R_m$, $\alpha_1$, $\alpha_2$ and $\beta$. -/
structure Params where
  /-- The basic reproduction number $R_0 = \lambda k p/(d_T d_I d_V)$. -/
  R0 : ℝ
  /-- The proliferation reproduction number $R_m = \rho/(Ck)$. -/
  Rm : ℝ
  /-- The ratio $\alpha_1 = d_I/d_T$. -/
  α₁ : ℝ
  /-- The ratio $\alpha_2 = d_V/d_T$. -/
  α₂ : ℝ
  /-- The saturation parameter $\beta = d_T/(Ck)$. -/
  β : ℝ
  /-- The basic reproduction number is positive. -/
  R0_pos : 0 < R0
  /-- The proliferation reproduction number is positive. -/
  Rm_pos : 0 < Rm
  /-- The ratio of the infected-cell death rate to the T-cell death rate is positive. -/
  α₁_pos : 0 < α₁
  /-- The ratio of the clearance rate to the T-cell death rate is positive. -/
  α₂_pos : 0 < α₂
  /-- The saturation parameter is positive. -/
  β_pos : 0 < β

namespace Params

/-- **The right-hand side of the dimensionless system.** In the order $(T, I, V)$,

$$\Bigl(R_0 + \frac{R_m}{1 + \beta V}TV - TV - T,\ \alpha_1(TV - I),\ \alpha_2(I - V)\Bigr).$$

Source: S. Pankavich, N. Neri and D. Shutt, "Bistable dynamics and Hopf bifurcation in a
refined model of early stage HIV infection", *Discrete and Continuous Dynamical Systems - B*
25 (2020), 2867–2893, read in the preprint arXiv:1910.06280, whose numbering is used
here, Eq. (3CM*). -/
noncomputable def field (m : Params) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![m.R0 + m.Rm / (1 + m.β * x 2) * x 0 * x 2 - x 0 * x 2 - x 0,
    m.α₁ * (x 0 * x 2 - x 1),
    m.α₂ * (x 1 - x 2)]

/-- **The leading coefficient $a = \beta$ of the equilibrium quadratic.**

Source: S. Pankavich, N. Neri and D. Shutt, "Bistable dynamics and Hopf bifurcation in a
refined model of early stage HIV infection", *Discrete and Continuous Dynamical Systems - B*
25 (2020), 2867–2893, read in the preprint arXiv:1910.06280, whose numbering is used
here, Theorem 3.1. -/
def quadA (m : Params) : ℝ := m.β

/-- **The middle coefficient $b = 1 - R_m + \beta(1 - R_0)$ of the equilibrium quadratic.**

Source: S. Pankavich, N. Neri and D. Shutt, "Bistable dynamics and Hopf bifurcation in a
refined model of early stage HIV infection", *Discrete and Continuous Dynamical Systems - B*
25 (2020), 2867–2893, read in the preprint arXiv:1910.06280, whose numbering is used
here, Theorem 3.1. -/
def quadB (m : Params) : ℝ := 1 - m.Rm + m.β * (1 - m.R0)

/-- **The constant coefficient $c = 1 - R_0$ of the equilibrium quadratic.**

Source: S. Pankavich, N. Neri and D. Shutt, "Bistable dynamics and Hopf bifurcation in a
refined model of early stage HIV infection", *Discrete and Continuous Dynamical Systems - B*
25 (2020), 2867–2893, read in the preprint arXiv:1910.06280, whose numbering is used
here, Theorem 3.1. -/
def quadC (m : Params) : ℝ := 1 - m.R0

/-- **The discriminant $b^2 - 4ac$ of the equilibrium quadratic.**

Source: S. Pankavich, N. Neri and D. Shutt, "Bistable dynamics and Hopf bifurcation in a
refined model of early stage HIV infection", *Discrete and Continuous Dynamical Systems - B*
25 (2020), 2867–2893, read in the preprint arXiv:1910.06280, whose numbering is used
here, Theorem 3.1 and the condition
(E_real). -/
def discriminant (m : Params) : ℝ := m.quadB ^ 2 - 4 * m.quadA * m.quadC

/-- **The larger root $\bar V_+ = (-b + \sqrt{b^2 - 4ac})/(2a)$.**

Source: S. Pankavich, N. Neri and D. Shutt, "Bistable dynamics and Hopf bifurcation in a
refined model of early stage HIV infection", *Discrete and Continuous Dynamical Systems - B*
25 (2020), 2867–2893, read in the preprint arXiv:1910.06280, whose numbering is used
here, Theorem 3.1. -/
noncomputable def viralPlus (m : Params) : ℝ :=
  (-m.quadB + Real.sqrt m.discriminant) / (2 * m.quadA)

/-- **The smaller root $\bar V_- = (-b - \sqrt{b^2 - 4ac})/(2a)$.**

Source: S. Pankavich, N. Neri and D. Shutt, "Bistable dynamics and Hopf bifurcation in a
refined model of early stage HIV infection", *Discrete and Continuous Dynamical Systems - B*
25 (2020), 2867–2893, read in the preprint arXiv:1910.06280, whose numbering is used
here, Theorem 3.1. -/
noncomputable def viralMinus (m : Params) : ℝ :=
  (-m.quadB - Real.sqrt m.discriminant) / (2 * m.quadA)

/-- **The infection-free state $E_u = (R_0, 0, 0)$.**

Source: S. Pankavich, N. Neri and D. Shutt, "Bistable dynamics and Hopf bifurcation in a
refined model of early stage HIV infection", *Discrete and Continuous Dynamical Systems - B*
25 (2020), 2867–2893, read in the preprint arXiv:1910.06280, whose numbering is used
here, Theorem 3.1. -/
noncomputable def uninfected (m : Params) : Fin 3 → ℝ := ![m.R0, 0, 0]

/-- **The infected state $E_i^+ = (1, \bar V_+, \bar V_+)$.**

Source: S. Pankavich, N. Neri and D. Shutt, "Bistable dynamics and Hopf bifurcation in a
refined model of early stage HIV infection", *Discrete and Continuous Dynamical Systems - B*
25 (2020), 2867–2893, read in the preprint arXiv:1910.06280, whose numbering is used
here, Theorem 3.1. -/
noncomputable def infectedPlus (m : Params) : Fin 3 → ℝ := ![1, m.viralPlus, m.viralPlus]

/-- **The infected state $E_i^- = (1, \bar V_-, \bar V_-)$.**

Source: S. Pankavich, N. Neri and D. Shutt, "Bistable dynamics and Hopf bifurcation in a
refined model of early stage HIV infection", *Discrete and Continuous Dynamical Systems - B*
25 (2020), 2867–2893, read in the preprint arXiv:1910.06280, whose numbering is used
here, Theorem 3.1. -/
noncomputable def infectedMinus (m : Params) : Fin 3 → ℝ := ![1, m.viralMinus, m.viralMinus]

/-- **The Jacobian at an infected equilibrium with viral load $\bar V$.** The matrix

$$\begin{pmatrix} -R_0 & 0 & \frac{R_m}{(1 + \beta\bar V)^2} - 1 \\
\alpha_1 \bar V & -\alpha_1 & \alpha_1 \\ 0 & \alpha_2 & -\alpha_2\end{pmatrix},$$

in the order $(T, I, V)$, at the state $(1, \bar V, \bar V)$.

Source: S. Pankavich, N. Neri and D. Shutt, "Bistable dynamics and Hopf bifurcation in a
refined model of early stage HIV infection", *Discrete and Continuous Dynamical Systems - B*
25 (2020), 2867–2893, read in the preprint arXiv:1910.06280, whose numbering is used
here, Section 4.1, the display of
$\nabla f(E_i^+)$. -/
noncomputable def jacobianInfected (m : Params) (V : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-m.R0, 0, m.Rm / (1 + m.β * V) ^ 2 - 1;
     m.α₁ * V, -m.α₁, m.α₁;
     0, m.α₂, -m.α₂]

/-- **The constant coefficient of the characteristic polynomial at an infected equilibrium.**
$d_0 = \frac{\alpha_1\alpha_2}{1 + \beta\bar V}[\beta\bar V^2 + R_0 - 1]$, the form the source
reaches from the quadratic the equilibrium solves.

Source: S. Pankavich, N. Neri and D. Shutt, "Bistable dynamics and Hopf bifurcation in a
refined model of early stage HIV infection", *Discrete and Continuous Dynamical Systems - B*
25 (2020), 2867–2893, read in the preprint arXiv:1910.06280, whose numbering is used
here, Section 4.1, Eq. (d0). -/
noncomputable def charCoeff0 (m : Params) (V : ℝ) : ℝ :=
  m.α₁ * m.α₂ / (1 + m.β * V) * (m.β * V ^ 2 + m.R0 - 1)

/-- **The linear coefficient of the characteristic polynomial.** $d_1 = (\alpha_1 + \alpha_2)R_0$.

Source: S. Pankavich, N. Neri and D. Shutt, "Bistable dynamics and Hopf bifurcation in a
refined model of early stage HIV infection", *Discrete and Continuous Dynamical Systems - B*
25 (2020), 2867–2893, read in the preprint arXiv:1910.06280, whose numbering is used
here, Section 4.1. -/
def charCoeff1 (m : Params) : ℝ := (m.α₁ + m.α₂) * m.R0

/-- **The quadratic coefficient of the characteristic polynomial.**
$d_2 = \alpha_1 + \alpha_2 + R_0$.

Source: S. Pankavich, N. Neri and D. Shutt, "Bistable dynamics and Hopf bifurcation in a
refined model of early stage HIV infection", *Discrete and Continuous Dynamical Systems - B*
25 (2020), 2867–2893, read in the preprint arXiv:1910.06280, whose numbering is used
here, Section 4.1. -/
def charCoeff2 (m : Params) : ℝ := m.α₁ + m.α₂ + m.R0

/-- **The second Hurwitz determinant $D_2 = d_1 d_2 - d_0$.** The stability condition of the
source's Theorem 4.1 is $d_0 < d_1 d_2$, that is $D_2 > 0$, and the Hopf bifurcation happens
where $D_2$ vanishes.

Source: S. Pankavich, N. Neri and D. Shutt, "Bistable dynamics and Hopf bifurcation in a
refined model of early stage HIV infection", *Discrete and Continuous Dynamical Systems - B*
25 (2020), 2867–2893, read in the preprint arXiv:1910.06280, whose numbering is used
here, Section 4.1, the definition of
$D_2(R_m)$. -/
noncomputable def hurwitzDet2 (m : Params) (V : ℝ) : ℝ :=
  m.charCoeff1 * m.charCoeff2 - m.charCoeff0 V

end Params

end Domains.Biology.Epidemiology.HomeostaticProliferationHIV

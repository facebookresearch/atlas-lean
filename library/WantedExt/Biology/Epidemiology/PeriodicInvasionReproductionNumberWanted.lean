/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import MathlibExt.ControlTheory.TimeVarying.Transition

/-! # Invasion reproduction number of a periodic epidemic model

The invasion reproduction number of an $\omega$-periodic compartmental model with resident
infections is the spectral radius of the next infection operator at the resident periodic state.
This file defines it and states its threshold theorem: its characterization through monodromy
matrices, and the stability or instability of the resident periodic state.

## References

* C. Mitchell and C. Kribs, "Invasion reproductive numbers for periodic epidemic models",
  *Infectious Disease Modelling* 4 (2019), 124–141, https://doi.org/10.1016/j.idm.2019.04.002.
* W. Wang and X.-Q. Zhao, "Threshold dynamics for compartmental epidemic models in periodic
  environments", *Journal of Dynamics and Differential Equations* 20 (2008), 699–717,
  https://doi.org/10.1007/s10884-008-9111-8.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.PeriodicInvasionReproductionNumberWanted

open Filter MeasureTheory Set
open scoped ENNReal Topology

variable {m p : ℕ}

/-- The principal fundamental matrix at time $0$ of the linear system $\dot y = A(t)\,y$: a matrix
function $\Phi$ with $\Phi(0) = I$ and $\Phi'(t) = A(t)\,\Phi(t)$ for every $t$, chosen with
`Classical.epsilon`. For continuous $A$ exactly one such $\Phi$ exists (global existence and
uniqueness for linear systems, as in
`MathlibExt.Analysis.ODE.LinearSystemFundamentalMatrixWanted.fundamental_matrix_linear_system`);
otherwise the value is unspecified. Its value $\Phi(\omega)$ for an $\omega$-periodic $A$ is the
monodromy matrix of the system.

Source: W. Wang and X.-Q. Zhao, "Threshold dynamics for compartmental epidemic models in periodic
environments", *Journal of Dynamics and Differential Equations* 20 (2008), 699–717,
https://doi.org/10.1007/s10884-008-9111-8, Section 2. -/
noncomputable def principalMatrix (A : ℝ → Matrix (Fin m) (Fin m) ℝ) :
    ℝ → Matrix (Fin m) (Fin m) ℝ :=
  Classical.epsilon fun Φ : ℝ → Matrix (Fin m) (Fin m) ℝ =>
    Φ 0 = 1 ∧ ∀ t, HasDerivAt Φ (A t * Φ t) t

/-- The evolution operator of the linear system $\dot y = A(t)\,y$:
$Y(t, s) = \Phi(t)\,\Phi(s)^{-1}$, with $\Phi$ the principal fundamental matrix
(`principalMatrix`). For continuous $A$, $Y(s, s) = I$ and $\partial_t Y(t, s) = A(t)\,Y(t, s)$,
so $Y(t, s)\,y_0$ is the value at time $t$ of the solution with value $y_0$ at time $s$.

Source: W. Wang and X.-Q. Zhao, "Threshold dynamics for compartmental epidemic models in periodic
environments", *Journal of Dynamics and Differential Equations* 20 (2008), 699–717,
https://doi.org/10.1007/s10884-008-9111-8, Section 2. -/
noncomputable def evolutionOperator (A : ℝ → Matrix (Fin m) (Fin m) ℝ) (t s : ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  ControlTheory.transition (principalMatrix A) t s

/-- The next infection operator $L$ of an $\omega$-periodic pair $(F, V)$ of $m \times m$
matrices, acting on functions $\Gamma : \mathbb{R} \to \mathbb{C}^m$:

$$(L\Gamma)(t) = \int_0^\infty Y(t, t-a)\, F(t-a)\, \Gamma(t-a)\, da,$$

where $Y$ is the evolution operator of $\dot y = -V(t)\,y$ (`evolutionOperator`). The source
defines $L$ on real functions; it is applied here to complex ones (the same real kernel acting
on real and imaginary parts), so that its spectrum is the complex one. Where the integrand is not
integrable, the Lean integral is $0$.

Source: W. Wang and X.-Q. Zhao, "Threshold dynamics for compartmental epidemic models in periodic
environments", *Journal of Dynamics and Differential Equations* 20 (2008), 699–717,
https://doi.org/10.1007/s10884-008-9111-8, Section 2; C. Mitchell and C. Kribs, "Invasion
reproductive numbers for periodic epidemic models", *Infectious Disease Modelling* 4 (2019),
124–141, https://doi.org/10.1016/j.idm.2019.04.002, Appendix A, Eq. (25). -/
noncomputable def nextInfectionOperator (F V : ℝ → Matrix (Fin m) (Fin m) ℝ)
    (Γ : ℝ → Fin m → ℂ) (t : ℝ) : Fin m → ℂ :=
  ∫ a in Ioi (0 : ℝ),
    ((evolutionOperator (fun s => -V s) t (t - a) * F (t - a)).map (algebraMap ℝ ℂ)).mulVec
      (Γ (t - a))

/-- The continuous $\omega$-periodic functions $\mathbb{R} \to \mathbb{C}^m$, the
(complexified) space on which the next infection operator acts. -/
def periodicContinuous (m : ℕ) (ω : ℝ) : Set (ℝ → Fin m → ℂ) :=
  {Γ | Continuous Γ ∧ Function.Periodic Γ ω}

/-- The spectral radius $\rho(L)$ of the next infection operator $L$ of $(F, V)$
(`nextInfectionOperator`) on the continuous $\omega$-periodic functions
(`periodicContinuous`): the supremum of $|\mu|$ over the spectrum of $L$, the complex numbers
$\mu$ for which $\mu - L$ is not a bijection of that space onto itself. For a bounded operator
on this Banach space (with the maximum norm) these are the $\mu$ for which $\mu - L$ has no
bounded inverse, by the bounded inverse theorem. If the spectrum is empty or unbounded (which
cannot happen for a bounded operator), the real supremum is $0$ in Lean.

Source: W. Wang and X.-Q. Zhao, "Threshold dynamics for compartmental epidemic models in periodic
environments", *Journal of Dynamics and Differential Equations* 20 (2008), 699–717,
https://doi.org/10.1007/s10884-008-9111-8, Section 2. -/
noncomputable def nextInfectionSpectralRadius (ω : ℝ) (F V : ℝ → Matrix (Fin m) (Fin m) ℝ) :
    ℝ :=
  sSup ((fun μ : ℂ => ‖μ‖) ''
    {μ : ℂ | ¬ BijOn (fun Γ => μ • Γ - nextInfectionOperator F V Γ)
      (periodicContinuous m ω) (periodicContinuous m ω)})

/-- The Jacobian matrix of the infected block: for a rate
$G : \mathbb{R} \times \mathbb{R}^{m+p} \to \mathbb{R}^{m+p}$ and a curve $x^0$, the
$m \times m$ matrix
$\big(\partial G_i/\partial x_j(t, x^0(t))\big)_{1 \le i, j \le m}$ over the first $m$
compartments, the derivative being taken within the nonnegative orthant
$\mathbb{R}^{m+p}_{\ge 0}$.

Source: C. Mitchell and C. Kribs, "Invasion reproductive numbers for periodic epidemic models",
*Infectious Disease Modelling* 4 (2019), 124–141, https://doi.org/10.1016/j.idm.2019.04.002,
Appendix A. -/
noncomputable def infectedJacobian (G : ℝ → (Fin (m + p) → ℝ) → Fin (m + p) → ℝ)
    (x₀ : ℝ → Fin (m + p) → ℝ) (t : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  fun i j => fderivWithin ℝ (G t) (Ici 0) (x₀ t) (Pi.single (Fin.castAdd p j) 1)
    (Fin.castAdd p i)

/-- The Jacobian matrix of the uninfected block: for a rate
$G : \mathbb{R} \times \mathbb{R}^{m+p} \to \mathbb{R}^{m+p}$ and a curve $x^0$, the
$p \times p$ matrix
$\big(\partial G_i/\partial x_j(t, x^0(t))\big)_{m + 1 \le i, j \le m + p}$ over the last $p$
compartments, the derivative being taken within the nonnegative orthant
$\mathbb{R}^{m+p}_{\ge 0}$.

Source: C. Mitchell and C. Kribs, "Invasion reproductive numbers for periodic epidemic models",
*Infectious Disease Modelling* 4 (2019), 124–141, https://doi.org/10.1016/j.idm.2019.04.002,
Appendix A, Eq. (20). -/
noncomputable def uninfectedJacobian (G : ℝ → (Fin (m + p) → ℝ) → Fin (m + p) → ℝ)
    (x₀ : ℝ → Fin (m + p) → ℝ) (t : ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  fun i j => fderivWithin ℝ (G t) (Ici 0) (x₀ t) (Pi.single (Fin.natAdd m j) 1)
    (Fin.natAdd m i)

/-- **Invasion reproduction number of a periodic epidemic model.** Let $k$ infections cocirculate
in an $(m+p)$-compartment model $\dot x_i = \mathcal F_i(t, x) - \mathcal V_i(t, x)$ with
$\omega$-periodic coefficients, and let $A$ be the set of resident infections. The first $m$
compartments are those carrying at least one infection outside $A$ (coinfection with a resident
included); every compartment carrying only resident infections counts as uninfected.
$\mathcal F_i$ is the rate of new infections with invading infections into compartment $i$ and
$\mathcal V_i = \mathcal V_i^- - \mathcal V_i^+$ the net rate of transfer out of it by all other
means. At an $\omega$-periodic solution $x^0$ (in the intended use, the $A$-endemic periodic
solution, whose first $m$ coordinates vanish), let
$F(t) = \big(\partial \mathcal F_i/\partial x_j(t, x^0(t))\big)_{1 \le i, j \le m}$ and
$V(t) = \big(\partial \mathcal V_i/\partial x_j(t, x^0(t))\big)_{1 \le i, j \le m}$
(`infectedJacobian`). The overall $A$-endemic invasion reproduction number is

$$\tilde{\mathcal R}_0^{A} = \rho(L),$$

the spectral radius (`nextInfectionSpectralRadius`) of the next infection operator
$(L\Gamma)(t) = \int_0^\infty Y(t, t-a)\, F(t-a)\, \Gamma(t-a)\, da$ of $(F, V)$
(`nextInfectionOperator`), where $Y$ is the evolution operator of $\dot y = -V(t)\,y$. The
source takes $L$ on the continuous $\omega$-periodic functions $\mathbb{R} \to \mathbb{R}^m$;
here, as in `nextInfectionOperator`, $L$ acts on the complexified space of continuous
$\omega$-periodic functions $\mathbb{R} \to \mathbb{C}^m$, which has the same spectral radius.

Source: C. Mitchell and C. Kribs, "Invasion reproductive numbers for periodic epidemic models",
*Infectious Disease Modelling* 4 (2019), 124–141, https://doi.org/10.1016/j.idm.2019.04.002,
Sections 2.1 and 2.2.2, Appendix A; W. Wang and X.-Q. Zhao, "Threshold dynamics for
compartmental epidemic models in periodic environments", *Journal of Dynamics and Differential
Equations* 20 (2008), 699–717, https://doi.org/10.1007/s10884-008-9111-8, Section 2. -/
noncomputable def invasionReproductionNumber (ω : ℝ)
    (𝓕 𝓥 : ℝ → (Fin (m + p) → ℝ) → Fin (m + p) → ℝ) (x₀ : ℝ → Fin (m + p) → ℝ) : ℝ :=
  nextInfectionSpectralRadius ω (infectedJacobian 𝓕 x₀) (infectedJacobian 𝓥 x₀)

/-- A rate $G : \mathbb{R} \times \mathbb{R}^{n} \to \mathbb{R}^{n}$ of an $\omega$-periodic
compartmental model, as in hypotheses (A1) and (A2) of the source: on
$\mathbb{R} \times \mathbb{R}^n_{\ge 0}$ every component of $G$ is nonnegative and continuous,
$G$ is differentiable in $x$ within the orthant $\mathbb{R}^n_{\ge 0}$ with derivative continuous
in $(t, x)$, and $G(t + \omega, x) = G(t, x)$ for all $t$ and all $x \ge 0$.

Source: C. Mitchell and C. Kribs, "Invasion reproductive numbers for periodic epidemic models",
*Infectious Disease Modelling* 4 (2019), 124–141, https://doi.org/10.1016/j.idm.2019.04.002,
Appendix A, (A1)–(A2). -/
def IsPeriodicRate {n : ℕ} (ω : ℝ) (G : ℝ → (Fin n → ℝ) → Fin n → ℝ) : Prop :=
  (∀ t x, 0 ≤ x → 0 ≤ G t x) ∧
    ContinuousOn (fun q : ℝ × (Fin n → ℝ) => G q.1 q.2) (univ ×ˢ Ici 0) ∧
    (∀ t, DifferentiableOn ℝ (G t) (Ici 0)) ∧
    ContinuousOn (fun q : ℝ × (Fin n → ℝ) => fderivWithin ℝ (G q.1) (Ici 0) q.2)
      (univ ×ˢ Ici 0) ∧
    ∀ t x, 0 ≤ x → G (t + ω) x = G t x

/-- A solution of $\dot x = f(t, x)$ on a set $s$ of times with values in the nonnegative
orthant: $x(t) \ge 0$ and $x$ has derivative $f(t, x(t))$ within $s$ at every $t \in s$. -/
def IsNonnegSolutionOn {n : ℕ} (f : ℝ → (Fin n → ℝ) → Fin n → ℝ) (x : ℝ → Fin n → ℝ)
    (s : Set ℝ) : Prop :=
  ∀ t ∈ s, 0 ≤ x t ∧ HasDerivWithinAt x (f t (x t)) s t

/-- Local asymptotic stability of a solution $x^0$ of $\dot x = f(t, x)$ among nonnegative
solutions started at time $0$: Lyapunov stability on every finite time segment, and an
initial neighbourhood from which a forward solution exists and every forward solution converges
to $x^0$. -/
def IsLocallyAsymptoticallyStable {n : ℕ} (f : ℝ → (Fin n → ℝ) → Fin n → ℝ)
    (x₀ : ℝ → Fin n → ℝ) : Prop :=
  (∀ ε > 0, ∃ δ > 0, ∀ T ≥ 0, ∀ x : ℝ → Fin n → ℝ, IsNonnegSolutionOn f x (Icc 0 T) →
    ‖x 0 - x₀ 0‖ < δ → ∀ t ∈ Icc 0 T, ‖x t - x₀ t‖ < ε) ∧
  ∃ δ > 0, ∀ y : Fin n → ℝ, 0 ≤ y → ‖y - x₀ 0‖ < δ →
    (∃ x : ℝ → Fin n → ℝ, x 0 = y ∧ IsNonnegSolutionOn f x (Ici 0)) ∧
    ∀ x : ℝ → Fin n → ℝ, x 0 = y → IsNonnegSolutionOn f x (Ici 0) →
      Tendsto (fun t => x t - x₀ t) atTop (𝓝 0)

/-- Instability of a solution $x^0$ of $\dot x = f(t, x)$ among nonnegative solutions started at
time $0$: for some $\varepsilon > 0$, nonnegative solutions starting arbitrarily close to
$x^0(0)$ reach distance at least $\varepsilon$ from $x^0$ at some time $T \ge 0$. -/
def IsUnstable {n : ℕ} (f : ℝ → (Fin n → ℝ) → Fin n → ℝ) (x₀ : ℝ → Fin n → ℝ) : Prop :=
  ∃ ε > 0, ∀ δ > 0, ∃ T ≥ 0, ∃ x : ℝ → Fin n → ℝ,
    IsNonnegSolutionOn f x (Icc 0 T) ∧ ‖x 0 - x₀ 0‖ < δ ∧ ε ≤ ‖x T - x₀ T‖

/-- **Threshold theorem for the invasion reproduction number of a periodic epidemic model.**
Consider the $\omega$-periodic model $\dot x = f(t, x) = \mathcal F(t, x) - \mathcal V(t, x)$ on
$\mathbb{R}^{m+p}_{\ge 0}$ of `invasionReproductionNumber`, with
$\mathcal V = \mathcal V^- - \mathcal V^+$, where the first $m$ compartments carry the invading
infections. Assume the hypotheses (A1)–(A7) of the source:

* (A1)–(A2): $\mathcal F$, $\mathcal V^+$ and $\mathcal V^-$ are rates as in `IsPeriodicRate`;
* (A3): on the orthant, $\mathcal V^-_i(t, x) = 0$ whenever $x_i = 0$ (the source's second
  clause, $\mathcal V^-_i(t, x) = 0$ for $i \le m$ whenever $x$ is free of invading infections,
  that is $x_j = 0$ for all $j \le m$, is a special case);
* (A4): $\mathcal F_i = 0$ on the orthant for $i > m$;
* (A5): for $x$ in the orthant free of invading infections, $\mathcal F_i(t, x) = 0$ and
  $\mathcal V^+_i(t, x) = 0$ for $i \le m$;
* $x^0$ is a nonnegative $\omega$-periodic solution free of invading infections (in the intended
  use, the $A$-endemic periodic solution);
* (A6): $\rho(\Phi_M(\omega)) < 1$, where $\Phi_M$ is the principal fundamental matrix of
  $\dot z = M(t)\,z$ and $M(t) = \big(\partial f_i/\partial x_j(t, x^0(t))\big)_{i, j > m}$
  (`uninfectedJacobian`): $x^0$ is linearly asymptotically stable in the subspace free of
  invading infections;
* (A7): $\rho(\Phi_{-V}(\omega)) < 1$, so the evolution operator $Y(t, s)$ of
  $\dot y = -V(t)\,y$ is exponentially stable.

Here $\rho$ of a real matrix is the largest modulus of its complex eigenvalues. Let
$F$, $V$ be as in `invasionReproductionNumber`,
$\tilde{\mathcal R}_0^{A} = \rho(L)$ the invasion reproduction number, $W(t, s, \lambda)$ the
evolution operator of $\dot w = \big(-V(t) + \tfrac{1}{\lambda} F(t)\big) w$ for $\lambda > 0$,
and $\Phi_{F-V}$ the principal fundamental matrix of $\dot y = (F(t) - V(t))\,y$. Then:

1. if $\tilde{\mathcal R}_0^{A} > 0$, then $\lambda = \tilde{\mathcal R}_0^{A}$ is the unique
   positive solution of $\rho(W(\omega, 0, \lambda)) = 1$; and $\tilde{\mathcal R}_0^{A} = 0$ if
   and only if $\rho(W(\omega, 0, \lambda)) < 1$ for all $\lambda > 0$;
2. $\tilde{\mathcal R}_0^{A} - 1$ and $\rho(\Phi_{F-V}(\omega)) - 1$ have the same sign: both
   negative, both zero, or both positive;
3. $x^0$ is locally asymptotically stable (`IsLocallyAsymptoticallyStable`) if
   $\tilde{\mathcal R}_0^{A} < 1$ and unstable (`IsUnstable`) if $\tilde{\mathcal R}_0^{A} > 1$,
   among nonnegative solutions started at time $0$.

The hypotheses do not require the resident infections to be present in $x^0$. With no resident
infections ($A = \varnothing$), this is Wang and Zhao's threshold theorem for the basic
reproduction number at a disease-free periodic solution.

Source: C. Mitchell and C. Kribs, "Invasion reproductive numbers for periodic epidemic models",
*Infectious Disease Modelling* 4 (2019), 124–141, https://doi.org/10.1016/j.idm.2019.04.002,
Section 2.2.2, Theorems (2.1)–(2.2), Appendix A; W. Wang and X.-Q. Zhao, "Threshold dynamics for
compartmental epidemic models in periodic environments", *Journal of Dynamics and Differential
Equations* 20 (2008), 699–717, https://doi.org/10.1007/s10884-008-9111-8, Theorems 2.1–2.2. -/
public theorem_wanted invasionReproductionNumber_threshold (ω : ℝ) (hω : 0 < ω)
    (𝓕 𝓥p 𝓥m : ℝ → (Fin (m + p) → ℝ) → Fin (m + p) → ℝ) (x₀ : ℝ → Fin (m + p) → ℝ)
    (h𝓕 : IsPeriodicRate ω 𝓕) (h𝓥p : IsPeriodicRate ω 𝓥p) (h𝓥m : IsPeriodicRate ω 𝓥m)
    (hA3 : ∀ t x, 0 ≤ x → ∀ i, x i = 0 → 𝓥m t x i = 0)
    (hA4 : ∀ t x, 0 ≤ x → ∀ i : Fin p, 𝓕 t x (Fin.natAdd m i) = 0)
    (hA5 : ∀ t x, 0 ≤ x → (∀ j : Fin m, x (Fin.castAdd p j) = 0) →
      ∀ i : Fin m, 𝓕 t x (Fin.castAdd p i) = 0 ∧ 𝓥p t x (Fin.castAdd p i) = 0)
    (hx₀ : ∀ t, HasDerivAt x₀ (𝓕 t (x₀ t) - (𝓥m t (x₀ t) - 𝓥p t (x₀ t))) t)
    (hx₀per : Function.Periodic x₀ ω) (hx₀nonneg : ∀ t, 0 ≤ x₀ t)
    (hx₀free : ∀ t (j : Fin m), x₀ t (Fin.castAdd p j) = 0)
    (hA6 : spectralRadius ℂ ((principalMatrix (uninfectedJacobian
      (fun t x => 𝓕 t x - (𝓥m t x - 𝓥p t x)) x₀) ω).map (algebraMap ℝ ℂ)) < 1)
    (hA7 : spectralRadius ℂ ((principalMatrix (fun t =>
      -infectedJacobian (fun t x => 𝓥m t x - 𝓥p t x) x₀ t) ω).map (algebraMap ℝ ℂ)) < 1) :
    let f : ℝ → (Fin (m + p) → ℝ) → Fin (m + p) → ℝ := fun t x => 𝓕 t x - (𝓥m t x - 𝓥p t x)
    let F := infectedJacobian 𝓕 x₀
    let V := infectedJacobian (fun t x => 𝓥m t x - 𝓥p t x) x₀
    let R := invasionReproductionNumber ω 𝓕 (fun t x => 𝓥m t x - 𝓥p t x) x₀
    let ρW : ℝ → ℝ≥0∞ := fun lam => spectralRadius ℂ
      ((evolutionOperator (fun t => -V t + lam⁻¹ • F t) ω 0).map (algebraMap ℝ ℂ))
    let ρΦ : ℝ≥0∞ := spectralRadius ℂ
      ((principalMatrix (fun t => F t - V t) ω).map (algebraMap ℝ ℂ))
    (0 < R → ρW R = 1 ∧ ∀ lam > 0, ρW lam = 1 → lam = R) ∧
      (R = 0 ↔ ∀ lam > 0, ρW lam < 1) ∧
      (R < 1 ↔ ρΦ < 1) ∧ (R = 1 ↔ ρΦ = 1) ∧ (1 < R ↔ 1 < ρΦ) ∧
      (R < 1 → IsLocallyAsymptoticallyStable f x₀) ∧
      (1 < R → IsUnstable f x₀)

end WantedExt.Biology.Epidemiology.PeriodicInvasionReproductionNumberWanted

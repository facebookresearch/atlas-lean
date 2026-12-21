/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Protoplanetary disk stability and migration

Formal target statements for two theorems on rotating disks:

1. **Goldreich–Tremaine**: the Lindblad resonant torque formula and its Keplerian signs.
2. **Lynden-Bell–Pringle**: the self-similar viscous spreading solution.
-/

set_option autoImplicit false

open Filter Set

namespace WantedExt.EarthScience.ProtoplanetaryDiskStabilityMigrationWanted

noncomputable section

/-! ## Goldreich–Tremaine -/

-- Lindblad discriminant. $D(r) = \kappa^2 - m^2(\Omega - \Omega_p)^2$.
private def lindbladD (Ω κ : ℝ → ℝ) (Ωp : ℝ) (m : ℕ) (r : ℝ) : ℝ :=
  κ r ^ 2 - (m : ℝ) ^ 2 * (Ω r - Ωp) ^ 2

-- Lindblad forcing amplitude. $\Psi(r) = r\,d\Phi_m/dr + \frac{2\Omega}{\Omega - \Omega_p}\Phi_m$.
private def lindbladForcing (Ω Φm : ℝ → ℝ) (Ωp r : ℝ) : ℝ :=
  r * deriv Φm r + 2 * Ω r / (Ω r - Ωp) * Φm r

-- Lindblad resonant torque. Goldreich–Tremaine torque on the disk at a Lindblad resonance $r_L$:
-- $T_m = -\frac{m\pi^2\Sigma}{r\,dD/dr}\Psi^2$ evaluated at $r = r_L$.
private def lindbladTorque (Sd Ω κ Φm : ℝ → ℝ) (Ωp : ℝ) (m : ℕ) (rL : ℝ) : ℝ :=
  -((m : ℝ) * Real.pi ^ 2 * Sd rL / (rL * deriv (lindbladD Ω κ Ωp m) rL)) *
    lindbladForcing Ω Φm Ωp rL ^ 2

/-- **Goldreich–Tremaine Lindblad resonant torque theorem.**
For a disk $(\Sigma, \Omega, \kappa)$ forced by the $m$-th component $\Phi_m$, $m \ge 1$, of a
potential rotating at $\Omega_p$, let $D(r) = \kappa^2 - m^2(\Omega - \Omega_p)^2$,
$\Psi(r) = r\,d\Phi_m/dr + \frac{2\Omega}{\Omega - \Omega_p}\Phi_m$ and, at a Lindblad resonance
$r_L > 0$ ($D(r_L) = 0$, $D'(r_L) \ne 0$), $T_m = -\frac{m\pi^2\Sigma}{r\,dD/dr}\Psi^2$ evaluated at
$r = r_L$. Then:
1. the torque absorbed with weak local (Lorentzian) damping of strength $\epsilon$, $\int w\,dr$
   with
   $w = -\operatorname{sgn}(D'(r_L))\frac{m\pi\Sigma\Psi^2}{r}\frac{\epsilon}{D^2 + \epsilon^2}$
   over an interval $[r_L - \delta, r_L + \delta]$, $0 < \delta < r_L$, on which $D$ is
   continuously differentiable, $\Sigma$ and $\Psi$ are continuous, and $D$ has no zero other than
   $r_L$, tends as $\epsilon \to 0^+$ to $T_m$;
2. for a Keplerian disk ($\kappa = \Omega = \sqrt{GM/r^3}$, $GM > 0$) perturbed at
   $\Omega_p = \Omega(r_p)$, $r_p > 0$, and $m \ge 2$, the inner ($m(\Omega - \Omega_p) = \kappa$)
   and outer ($m(\Omega - \Omega_p) = -\kappa$) resonances $r_I, r_O > 0$ satisfy
   $r_I < r_p < r_O$, are nondegenerate, and, where $\Sigma > 0$, $T_m \le 0$ at $r_I$ and
   $T_m \ge 0$ at $r_O$ (strictly when $\Psi \ne 0$).

Sources:
- P. Goldreich and S. Tremaine, The excitation of density waves at the Lindblad and corotation
  resonances by an external potential, *The Astrophysical Journal* 233 (1979), no. 3, pp.
  857-871, [DOI:10.1086/157448](https://doi.org/10.1086/157448), credited for the
  Lindblad-resonance torque formula and its signs at inner and outer resonances, as presented in
  P. J. Armitage, *Astrophysics of Planet Formation*, 2nd edition, Cambridge University Press
  (2020), Sections 7.1.2 (Physics of Gas Disk Torques) and 7.1.3 (Torque Formulae), pp. 251-257,
  [DOI:10.1017/9781108344227](https://doi.org/10.1017/9781108344227) (not read; unverified). -/
public theorem_wanted goldreich_tremaine_lindblad_resonant_torque :
    (∀ (Sd Ω κ Φm : ℝ → ℝ) (Ωp : ℝ) (m : ℕ) (rL δ : ℝ), 1 ≤ m → 0 < δ → δ < rL →
      ContDiffOn ℝ 1 (lindbladD Ω κ Ωp m) (Icc (rL - δ) (rL + δ)) →
      ContinuousOn Sd (Icc (rL - δ) (rL + δ)) →
      ContinuousOn (lindbladForcing Ω Φm Ωp) (Icc (rL - δ) (rL + δ)) →
      lindbladD Ω κ Ωp m rL = 0 → deriv (lindbladD Ω κ Ωp m) rL ≠ 0 →
      (∀ r ∈ Icc (rL - δ) (rL + δ), r ≠ rL → lindbladD Ω κ Ωp m r ≠ 0) →
      Tendsto (fun ε => ∫ r in (rL - δ)..(rL + δ),
          -((m : ℝ) * Real.pi * Sd r * lindbladForcing Ω Φm Ωp r ^ 2 / r) *
            (|deriv (lindbladD Ω κ Ωp m) rL| / deriv (lindbladD Ω κ Ωp m) rL) *
            (ε / (lindbladD Ω κ Ωp m r ^ 2 + ε ^ 2)))
        (nhdsWithin 0 (Ioi 0)) (nhds (lindbladTorque Sd Ω κ Φm Ωp m rL))) ∧
    (∀ (GM rp : ℝ) (Sd Φm : ℝ → ℝ) (m : ℕ), 0 < GM → 0 < rp → 2 ≤ m →
      ∀ rI rO : ℝ, 0 < rI → 0 < rO →
        (m : ℝ) * (Real.sqrt (GM / rI ^ 3) - Real.sqrt (GM / rp ^ 3)) =
          Real.sqrt (GM / rI ^ 3) →
        (m : ℝ) * (Real.sqrt (GM / rO ^ 3) - Real.sqrt (GM / rp ^ 3)) =
          -Real.sqrt (GM / rO ^ 3) →
        rI < rp ∧ rp < rO ∧
        lindbladD (fun r => Real.sqrt (GM / r ^ 3)) (fun r => Real.sqrt (GM / r ^ 3))
          (Real.sqrt (GM / rp ^ 3)) m rI = 0 ∧
        deriv (lindbladD (fun r => Real.sqrt (GM / r ^ 3)) (fun r => Real.sqrt (GM / r ^ 3))
          (Real.sqrt (GM / rp ^ 3)) m) rI ≠ 0 ∧
        lindbladD (fun r => Real.sqrt (GM / r ^ 3)) (fun r => Real.sqrt (GM / r ^ 3))
          (Real.sqrt (GM / rp ^ 3)) m rO = 0 ∧
        deriv (lindbladD (fun r => Real.sqrt (GM / r ^ 3)) (fun r => Real.sqrt (GM / r ^ 3))
          (Real.sqrt (GM / rp ^ 3)) m) rO ≠ 0 ∧
        (0 < Sd rI → lindbladTorque Sd (fun r => Real.sqrt (GM / r ^ 3))
            (fun r => Real.sqrt (GM / r ^ 3)) Φm (Real.sqrt (GM / rp ^ 3)) m rI ≤ 0 ∧
          (lindbladForcing (fun r => Real.sqrt (GM / r ^ 3)) Φm
              (Real.sqrt (GM / rp ^ 3)) rI ≠ 0 →
            lindbladTorque Sd (fun r => Real.sqrt (GM / r ^ 3))
              (fun r => Real.sqrt (GM / r ^ 3)) Φm (Real.sqrt (GM / rp ^ 3)) m rI < 0)) ∧
        (0 < Sd rO → 0 ≤ lindbladTorque Sd (fun r => Real.sqrt (GM / r ^ 3))
            (fun r => Real.sqrt (GM / r ^ 3)) Φm (Real.sqrt (GM / rp ^ 3)) m rO ∧
          (lindbladForcing (fun r => Real.sqrt (GM / r ^ 3)) Φm
              (Real.sqrt (GM / rp ^ 3)) rO ≠ 0 →
            0 < lindbladTorque Sd (fun r => Real.sqrt (GM / r ^ 3))
              (fun r => Real.sqrt (GM / r ^ 3)) Φm (Real.sqrt (GM / rp ^ 3)) m rO)))

/-! ## Lynden-Bell–Pringle -/

-- Power-law viscosity. $\nu(R) = \nu_1(R/R_1)^\gamma$.
private def lbpViscosity (ν₁ R₁ γ R : ℝ) : ℝ := ν₁ * (R / R₁) ^ γ

-- Viscous time. $t_\nu = R_1^2/(3(2 - \gamma)^2\nu_1)$.
private def lbpViscousTime (ν₁ R₁ γ : ℝ) : ℝ := R₁ ^ 2 / (3 * (2 - γ) ^ 2 * ν₁)

-- Self-similar surface density. With $r = R/R_1$ and $T = 1 + t/t_\nu$:
-- $\Sigma = \frac{C}{3\pi\nu_1 r^\gamma}\,T^{-(5/2 - \gamma)/(2 - \gamma)}\exp(-r^{2-\gamma}/T)$.
private def lbpSigma (C ν₁ R₁ γ R t : ℝ) : ℝ :=
  C / (3 * Real.pi * ν₁ * (R / R₁) ^ γ) *
    (1 + t / lbpViscousTime ν₁ R₁ γ) ^ (-((5 / 2 - γ) / (2 - γ))) *
    Real.exp (-((R / R₁) ^ (2 - γ) / (1 + t / lbpViscousTime ν₁ R₁ γ)))

-- Radial velocity. $v_R = -\frac{3}{\Sigma R^{1/2}}\,\partial_R(\nu\Sigma R^{1/2})$.
private def lbpRadialVelocity (C ν₁ R₁ γ R t : ℝ) : ℝ :=
  -(3 / (lbpSigma C ν₁ R₁ γ R t * Real.sqrt R)) *
    deriv (fun r => lbpViscosity ν₁ R₁ γ r * lbpSigma C ν₁ R₁ γ r t * Real.sqrt r) R

-- Transition radius. $R_t(t) = R_1\left(\frac{T}{2(2 - \gamma)}\right)^{1/(2-\gamma)}$, where
-- $T = 1 + t/t_\nu$.
private def lbpTransitionRadius (ν₁ R₁ γ t : ℝ) : ℝ :=
  R₁ * ((1 + t / lbpViscousTime ν₁ R₁ γ) / (2 * (2 - γ))) ^ (1 / (2 - γ))

/-- **Lynden-Bell–Pringle self-similar viscous disk spreading theorem.**
For a thin Keplerian disk about mass $M$ ($\Omega = \sqrt{GM/R^3}$, $GM > 0$) with viscosity
$\nu = \nu_1(R/R_1)^\gamma$, $R_1, \nu_1 > 0$, $\gamma < 2$, and every $C > 0$, let
$t_\nu = R_1^2/(3(2 - \gamma)^2\nu_1)$, $T = 1 + t/t_\nu$,
$\Sigma = \frac{C}{3\pi\nu_1 r^\gamma}\,T^{-(5/2 - \gamma)/(2 - \gamma)}\exp(-r^{2-\gamma}/T)$ with
$r = R/R_1$, $v_R = -\frac{3}{\Sigma R^{1/2}}\,\partial_R(\nu\Sigma R^{1/2})$ and
$R_t(t) = R_1\left(\frac{T}{2(2 - \gamma)}\right)^{1/(2-\gamma)}$. Then $\Sigma$ is an exact
solution of
$\partial_t\Sigma = \frac{3}{R}\partial_R\left[R^{1/2}\partial_R(\nu\Sigma R^{1/2})\right]$ for
$t \ge 0$, and:
1. the disk mass $M_d(t) = \int_0^\infty 2\pi R\Sigma\,dR$ equals $M_d(0)\,T^{-1/(2(2-\gamma))}$;
2. the angular momentum $\int_0^\infty 2\pi R^3\Omega\Sigma\,dR$ is independent of $t$;
3. $v_R < 0$ for $R < R_t(t)$ and $v_R > 0$ for $R > R_t(t)$, with $R_t(t) \to \infty$ as
   $t \to \infty$.

Sources:
- D. Lynden-Bell and J. E. Pringle, The evolution of viscous discs and the origin of the nebular
  variables, *Monthly Notices of the Royal Astronomical Society* 168 (1974), no. 3, pp. 603-637,
  [DOI:10.1093/mnras/168.3.603](https://doi.org/10.1093/mnras/168.3.603), credited for the
  self-similar solution with power-law viscosity, as presented in P. J. Armitage, *Astrophysics
  of Planet Formation*, 2nd edition, Cambridge University Press (2020), Section 3.2.2 (Solutions
  to the Disk Evolution Equation), pp. 91-95,
  [DOI:10.1017/9781108344227](https://doi.org/10.1017/9781108344227) (not read; unverified). -/
public theorem_wanted lynden_bell_pringle_viscous_disk_spreading
    (GM C ν₁ R₁ γ : ℝ) (hGM : 0 < GM) (hC : 0 < C) (hν : 0 < ν₁) (hR₁ : 0 < R₁)
    (hγ : γ < 2) :
    (∀ R > 0, ∀ t ≥ 0,
      deriv (fun s => lbpSigma C ν₁ R₁ γ R s) t =
        3 / R * deriv (fun r => Real.sqrt r *
          deriv (fun r' => lbpViscosity ν₁ R₁ γ r' * lbpSigma C ν₁ R₁ γ r' t * Real.sqrt r') r)
          R) ∧
    (∃ Md₀ > 0, ∀ t ≥ 0,
      Tendsto (fun X => ∫ R in (0 : ℝ)..X, 2 * Real.pi * R * lbpSigma C ν₁ R₁ γ R t) atTop
        (nhds (Md₀ * (1 + t / lbpViscousTime ν₁ R₁ γ) ^ (-(1 / (2 * (2 - γ))))))) ∧
    (∃ J₀ : ℝ, ∀ t ≥ 0,
      Tendsto (fun X => ∫ R in (0 : ℝ)..X,
          2 * Real.pi * R ^ 3 * Real.sqrt (GM / R ^ 3) * lbpSigma C ν₁ R₁ γ R t) atTop
        (nhds J₀)) ∧
    (∀ t ≥ 0, ∀ R > 0,
      (R < lbpTransitionRadius ν₁ R₁ γ t → lbpRadialVelocity C ν₁ R₁ γ R t < 0) ∧
      (lbpTransitionRadius ν₁ R₁ γ t < R → 0 < lbpRadialVelocity C ν₁ R₁ γ R t)) ∧
    Tendsto (lbpTransitionRadius ν₁ R₁ γ) atTop atTop

end

end WantedExt.EarthScience.ProtoplanetaryDiskStabilityMigrationWanted

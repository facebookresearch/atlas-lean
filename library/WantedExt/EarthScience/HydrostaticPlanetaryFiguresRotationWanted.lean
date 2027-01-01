/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fin.VecNotation

/-!
# Hydrostatic planetary figures and rotation

Formal target statements for three results on equilibrium figures of rotating
self-gravitating fluid planets:

1. Clairaut's theorem of geodesy $f + \beta = 5m/2 + O(f^2)$.
2. Clairaut's differential equation, Radau's equation and identity, and the
   Radau–Darwin moment-of-inertia theorem.
3. The Poincaré–Wavre theorem on barotropic rotation.

Space is modelled as coordinate vectors `Fin 3 → ℝ` with the Euclidean norm
written out explicitly; partial derivatives are directional derivatives along
the coordinate axes. The helper definitions are private to this module.
-/

set_option autoImplicit false

open Filter Set

namespace WantedExt.EarthScience.HydrostaticPlanetaryFiguresRotationWanted

noncomputable section

-- Points x = (x_0, x_1, x_2) of three-dimensional space.
private abbrev Point3 : Type := Fin 3 → ℝ

-- Euclidean norm |x| = sqrt(x_0^2 + x_1^2 + x_2^2).
private def euclidNorm (x : Point3) : ℝ := Real.sqrt (∑ i : Fin 3, x i ^ 2)

-- Partial derivative: d/dt f(x + t e_i) at t = 0.
private def pd (i : Fin 3) (f : Point3 → ℝ) (x : Point3) : ℝ :=
  deriv (fun t : ℝ => f (x + t • Pi.single i (1 : ℝ))) 0

-- Gradient vector (∂_0 f, ∂_1 f, ∂_2 f)(x).
private def grad3 (f : Point3 → ℝ) (x : Point3) : Point3 := fun i => pd i f x

-- Magnitude of the gradient.
private def gradNorm (f : Point3 → ℝ) (x : Point3) : ℝ := euclidNorm (grad3 f x)

-- Laplacian: sum of the second partial derivatives ∂_i ∂_i f.
private def laplacian3 (f : Point3 → ℝ) (x : Point3) : ℝ := ∑ i : Fin 3, pd i (pd i f) x

-- f is harmonic on U: C^2 near every point of U with zero Laplacian there.
private def IsHarmonicOn (f : Point3 → ℝ) (U : Set Point3) : Prop :=
  ∀ x ∈ U, ContDiffAt ℝ 2 f x ∧ laplacian3 f x = 0

-- Cross product in coordinates.
private def cross3 (u v : Point3) : Point3 :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

-- Curl of a vector field, in coordinates.
private def curl3 (g : Point3 → Point3) (x : Point3) : Point3 :=
  ![pd 1 (fun y => g y 2) x - pd 2 (fun y => g y 1) x,
    pd 2 (fun y => g y 0) x - pd 0 (fun y => g y 2) x,
    pd 0 (fun y => g y 1) x - pd 1 (fun y => g y 0) x]

-- Point with spherical coordinates (r, θ, φ), θ the co-latitude.
private def sphPoint (r θ φ : ℝ) : Point3 :=
  ![r * Real.sin θ * Real.cos φ, r * Real.sin θ * Real.sin φ, r * Real.cos θ]

-- Cylindrical radius s = sqrt(x_0^2 + x_1^2).
private def cylR (x : Point3) : ℝ := Real.sqrt (x 0 ^ 2 + x 1 ^ 2)

-- Rotation by angle α about the x_2-axis.
private def rotZ (α : ℝ) (x : Point3) : Point3 :=
  ![Real.cos α * x 0 - Real.sin α * x 1, Real.sin α * x 0 + Real.cos α * x 1, x 2]

-- Second Legendre polynomial P_2(t) = (3t^2 - 1)/2.
private def legendreP2 (t : ℝ) : ℝ := (3 * t ^ 2 - 1) / 2

-- Effective potential W = V + ω^2 (x_0^2 + x_1^2)/2 of a body rotating about the x_2-axis.
private def effectivePotential (V : Point3 → ℝ) (ω : ℝ) (x : Point3) : ℝ :=
  V x + (1 / 2 : ℝ) * ω ^ 2 * (x 0 ^ 2 + x 1 ^ 2)

-- Rotation parameter m = ω^2 a^3 / (G M).
private def rotationParameter (G M a ω : ℝ) : ℝ := ω ^ 2 * a ^ 3 / (G * M)

-- Exterior {r > ρ(θ)} of the axisymmetric closed surface r = ρ(θ).
private def exteriorOfFigure (ρf : ℝ → ℝ) : Set Point3 :=
  {x | ∃ r θ φ : ℝ, θ ∈ Icc 0 Real.pi ∧ ρf θ < r ∧ x = sphPoint r θ φ}

/-- **Clairaut's theorem of geodesy.**
Let $G, M, a > 0$, $K \ge 0$ and $f_0 > 0$. For each flattening $f \in (0, f_0)$ let the
surface $S_f$ of the planet be the axisymmetric surface $r = \rho_f(\theta)$, $0 \le \theta \le \pi$
($\theta$ the co-latitude), where $\rho_f > 0$ is $C^2$ on $[0, \pi]$,
$\rho_f(\pi - \theta) = \rho_f(\theta)$, $\rho_f(\pi/2) = a$ and $\rho_f(0) = a(1 - f)$, and where
$\rho_f(\theta) - a(1 - f\cos^2\theta)$ and its first two derivatives in $\theta$ are bounded in
absolute value by $K f^2$ on $[0, \pi]$, with one constant $K$ for the whole family. Let the
planet rotate with angular velocity $\omega_f$ about the $x_2$-axis, with
$m = \omega_f^2 a^3/(GM) \le K f$. Let $V_f$ be a $C^1$ function on $\mathbb{R}^3$ that is
harmonic ($C^2$ with zero Laplacian) in the exterior $r > \rho_f(\theta)$ of $S_f$, satisfies
$|V_f(x) - GM/|x|| \le C_f/|x|^3$ for all large $|x|$ (for some $C_f$), and is such that $S_f$ is
a level surface of $W_f = V_f + \omega_f^2 (x_0^2 + x_1^2)/2$. No hypothesis on an internal
density is made, and $V_f$ is not assumed to be the Newtonian potential of a body. Then there
are $C$, $f_1 \in (0, f_0]$ and $J_2(f)$ such that, for every $f \in (0, f_1)$, with
$g_e = |\nabla W_f|$ at the equatorial point $(a, 0, 0)$, $g_p = |\nabla W_f|$ at the pole
$(0, 0, a(1 - f))$ and $\beta = (g_p - g_e)/g_e$, each of the following holds up to an error of
at most $C f^2$: $V_f = (GM/r)[1 - J_2 (a/r)^2 P_2(\cos\theta)]$ at every exterior point with
spherical coordinates $(r, \theta, \lambda)$, where $P_2(t) = (3t^2 - 1)/2$;
$J_2 = (2f - m)/3$; the gravity $|\nabla W_f|$ at every point of $S_f$ of latitude
$\varphi = \pi/2 - \theta$ equals $g_e(1 + \beta \sin^2\varphi)$; and $f + \beta = 5m/2$.

Sources:
- A. C. Clairaut, *Théorie de la figure de la terre, tirée des principes de l'hydrostatique*,
  Durand, Paris, 1743, credited through W. A. Heiskanen and H. Moritz, *Physical Geodesy*, W. H.
  Freeman, San Francisco, 1967, Sec. 2-8, eq. (2-75), p. 69, and Sec. 2-10, eqs. (2-97) to
  (2-100), pp. 74-75 (not read; unverified).
- H. Moritz, *The Figure of the Earth: Theoretical Geodesy and the Earth's Interior*, Wichmann,
  Karlsruhe, 1990, Sec. 2.7, eq. (2-151), p. 51 (not read; unverified). -/
public theorem_wanted clairaut_theorem_of_geodesy
    (G M a K f₀ : ℝ) (hG : 0 < G) (hM : 0 < M) (ha : 0 < a) (hK : 0 ≤ K) (hf₀ : 0 < f₀)
    (ω : ℝ → ℝ) (ρf : ℝ → ℝ → ℝ) (V : ℝ → Point3 → ℝ) (W₀ : ℝ → ℝ)
    (hC2 : ∀ f ∈ Ioo 0 f₀, ContDiffOn ℝ 2 (ρf f) (Icc 0 Real.pi))
    (hpos : ∀ f ∈ Ioo 0 f₀, ∀ θ ∈ Icc 0 Real.pi, 0 < ρf f θ)
    (hsym : ∀ f ∈ Ioo 0 f₀, ∀ θ ∈ Icc 0 Real.pi, ρf f (Real.pi - θ) = ρf f θ)
    (hequator : ∀ f ∈ Ioo 0 f₀, ρf f (Real.pi / 2) = a)
    (hpole : ∀ f ∈ Ioo 0 f₀, ρf f 0 = a * (1 - f))
    (hshape : ∀ f ∈ Ioo 0 f₀, ∀ j ≤ 2, ∀ θ ∈ Icc 0 Real.pi,
      |iteratedDerivWithin j (fun t => ρf f t - a * (1 - f * Real.cos t ^ 2))
        (Icc 0 Real.pi) θ| ≤ K * f ^ 2)
    (hm : ∀ f ∈ Ioo 0 f₀, rotationParameter G M a (ω f) ≤ K * f)
    (hVreg : ∀ f ∈ Ioo 0 f₀, ContDiff ℝ 1 (V f))
    (hVharm : ∀ f ∈ Ioo 0 f₀, IsHarmonicOn (V f) (exteriorOfFigure (ρf f)))
    (hVfar : ∀ f ∈ Ioo 0 f₀, ∃ C₀ R₀ : ℝ, ∀ x : Point3, R₀ ≤ euclidNorm x →
      |V f x - G * M / euclidNorm x| ≤ C₀ / euclidNorm x ^ 3)
    (hlevel : ∀ f ∈ Ioo 0 f₀, ∀ θ ∈ Icc 0 Real.pi, ∀ φ : ℝ,
      effectivePotential (V f) (ω f) (sphPoint (ρf f θ) θ φ) = W₀ f) :
    ∃ (C f₁ : ℝ) (J₂ : ℝ → ℝ), 0 < f₁ ∧ f₁ ≤ f₀ ∧ ∀ f ∈ Ioo 0 f₁,
      let m := rotationParameter G M a (ω f)
      let W := effectivePotential (V f) (ω f)
      let ge := gradNorm W (sphPoint a (Real.pi / 2) 0)
      let gp := gradNorm W (sphPoint (a * (1 - f)) 0 0)
      let β := (gp - ge) / ge
      (∀ r θ φ : ℝ, θ ∈ Icc 0 Real.pi → ρf f θ < r →
        |V f (sphPoint r θ φ) -
          G * M / r * (1 - J₂ f * (a / r) ^ 2 * legendreP2 (Real.cos θ))| ≤ C * f ^ 2) ∧
      |J₂ f - (2 * f - m) / 3| ≤ C * f ^ 2 ∧
      (∀ θ ∈ Icc 0 Real.pi, ∀ φ : ℝ,
        |gradNorm W (sphPoint (ρf f θ) θ φ) - ge * (1 + β * Real.cos θ ^ 2)| ≤ C * f ^ 2) ∧
      |f + β - (5 / 2 : ℝ) * m| ≤ C * f ^ 2

-- Mean density (3/s^3) ∫_0^s ρ(t) t^2 dt inside mean radius s.
private def meanDensity (ρ : ℝ → ℝ) (s : ℝ) : ℝ :=
  3 / s ^ 3 * ∫ t in (0 : ℝ)..s, ρ t * t ^ 2

-- Admissible radial density on [0, R]: nonnegative, non-increasing, positive at some
-- s_1 in (0, R], and continuous within [0, R] off the finite set D.
private def IsRadialDensity (ρ : ℝ → ℝ) (R : ℝ) (D : Finset ℝ) : Prop :=
  (∀ s ∈ Icc 0 R, 0 ≤ ρ s) ∧ (∃ s₁ ∈ Ioc 0 R, 0 < ρ s₁) ∧ AntitoneOn ρ (Icc 0 R) ∧
    ∀ s ∈ Icc 0 R, s ∉ D → ContinuousWithinAt ρ (Icc 0 R) s

-- Derivative of ε within (0, R].
private def dWithin (ε : ℝ → ℝ) (R s : ℝ) : ℝ := derivWithin ε (Ioc 0 R) s

-- Regular solution of Clairaut's problem (see the docstring of the statement below).
private def IsClairautFlattening (ρ : ℝ → ℝ) (R : ℝ) (D : Finset ℝ) (m : ℝ) (ε : ℝ → ℝ) :
    Prop :=
  ContDiffOn ℝ 1 ε (Ioc 0 R) ∧
  (∀ s ∈ Ioo 0 R, s ∉ D →
    DifferentiableAt ℝ (dWithin ε R) s ∧
    s ^ 2 * deriv (dWithin ε R) s +
      6 * (ρ s / meanDensity ρ s) * (s * dWithin ε R s + ε s) - 6 * ε s = 0) ∧
  (∃ B : ℝ, ∀ s ∈ Ioc 0 R, |ε s| ≤ B) ∧
  Tendsto (fun s => s * dWithin ε R s) (nhdsWithin 0 (Ioi 0)) (nhds 0) ∧
  R * dWithin ε R R + 2 * ε R = (5 / 2 : ℝ) * m

-- Radau's function ψ(η) = (1 + η/2 - η^2/10) / sqrt(1 + η).
private def radauPsi (η : ℝ) : ℝ := (1 + η / 2 - η ^ 2 / 10) / Real.sqrt (1 + η)

/-- **Clairaut's equation and the Radau–Darwin moment-of-inertia theorem.**
Let $R, G > 0$ and $\omega \ne 0$, and let $\rho$ be a density on $[0, R]$ that is nonnegative,
non-increasing, positive at some $s_1 \in (0, R]$, and continuous within $[0, R]$ outside a
finite set $D$. Put $\bar\rho(s) = (3/s^3) \int_0^s \rho(t) t^2 \, dt$,
$M = 4\pi \int_0^R \rho(s) s^2 \, ds$ and $m = \omega^2 R^3/(GM)$. Call $\varepsilon$ a regular
solution of Clairaut's problem if $\varepsilon$ is $C^1$ on $(0, R]$; its derivative
$\varepsilon'$, taken within $(0, R]$, is differentiable at every $s \in (0, R) \setminus D$, where
$s^2 \varepsilon'' + 6(\rho/\bar\rho)(s\varepsilon' + \varepsilon) - 6\varepsilon = 0$;
$\varepsilon$ is bounded on $(0, R]$; $s\varepsilon'(s) \to 0$ as $s \to 0^+$; and
$R\varepsilon'(R) + 2\varepsilon(R) = 5m/2$. Then:
1. A regular solution $\varepsilon$ exists, and every regular solution equals it on $(0, R]$.
2. On $(0, R]$, $\varepsilon > 0$ and $\varepsilon$ is non-decreasing. The function
   $\eta = s\varepsilon'/\varepsilon$ tends to $0$ as $s \to 0^+$; at every
   $s \in (0, R) \setminus D$ it is differentiable and solves Radau's equation
   $s\eta' + \eta^2 - \eta - 6 + 6(\rho/\bar\rho)(\eta + 1) = 0$; it satisfies
   $0 \le \eta \le 3$ on $(0, R]$; and $\varepsilon(R) = 5m/(2(\eta(R) + 2))$.
3. Radau's identity $(\bar\rho s^5 \sqrt{1 + \eta})' = 5 \bar\rho s^4 \psi(\eta)$ holds at every
   $s \in (0, R) \setminus D$, where $\psi(\eta) = (1 + \eta/2 - \eta^2/10)/\sqrt{1 + \eta}$; and
   $|\psi(x) - 1| < 10^{-3}$ for every $x \in [0, 3/5]$.
4. With $C = (8\pi/3) \int_0^R \rho(s) s^4 \, ds$ and
   $\bar\psi = \int_0^R \bar\rho s^4 \psi(\eta) \, ds / \int_0^R \bar\rho s^4 \, ds$:
   $C/(MR^2) = (2/3)[1 - (2/(5\bar\psi)) \sqrt{1 + \eta(R)}]$ and
   $\eta(R) = 5m/(2\varepsilon(R)) - 2$; if $\eta \le 3/5$ on $(0, R]$, then
   $|\bar\psi - 1| < 10^{-3}$; and if $\rho$ is constant on $[0, R]$, then $\eta = 0$ on
   $(0, R]$, $\varepsilon(R) = 5m/4$ and $C/(MR^2) = 2/5$.

Sources:
- A. C. Clairaut, *Théorie de la figure de la terre, tirée des principes de l'hydrostatique*,
  Durand, Paris, 1743, credited through H. Moritz, *The Figure of the Earth: Theoretical Geodesy
  and the Earth's Interior*, Wichmann, Karlsruhe, 1990, Ch. 2, eq. (2-114), and W. A. Heiskanen
  and H. Moritz, *Physical Geodesy*, W. H. Freeman, San Francisco, 1967, Sec. 9-4, eq. (9-15),
  p. 340 (not read; unverified).
- R. Radau, Sur la loi des densités à l'intérieur de la Terre, *Comptes Rendus de l'Académie des
  Sciences de Paris* 100 (1885), credited through H. Moritz, *The Figure of the Earth:
  Theoretical Geodesy and the Earth's Interior*, Wichmann, Karlsruhe, 1990, Sec. 2.6 ("Radau's
  Transformation"), eqs. (2-121) to (2-136) and Table 2.1, pp. 46-48 (not read; unverified).
- G. H. Darwin, The theory of the figure of the earth carried to the second order of small
  quantities, *Monthly Notices of the Royal Astronomical Society* 60 (1899), pp. 82-124,
  [DOI:10.1093/mnras/60.2.82](https://doi.org/10.1093/mnras/60.2.82), credited through H.
  Moritz, *The Figure of the Earth: Theoretical Geodesy and the Earth's Interior*, Wichmann,
  Karlsruhe, 1990, Sec. 2.7 ("Moments of Inertia"), eqs. (2-137) to (2-154), pp. 49-51 (not
  read; unverified). -/
public theorem_wanted clairaut_ode_and_radau_darwin_inertia
    (ρ : ℝ → ℝ) (R G ω : ℝ) (D : Finset ℝ) (hR : 0 < R) (hG : 0 < G) (hω : ω ≠ 0)
    (hρ : IsRadialDensity ρ R D) :
    let M := 4 * Real.pi * ∫ s in (0 : ℝ)..R, ρ s * s ^ 2
    let m := ω ^ 2 * R ^ 3 / (G * M)
    ∃ ε : ℝ → ℝ, IsClairautFlattening ρ R D m ε ∧
      (∀ ε' : ℝ → ℝ, IsClairautFlattening ρ R D m ε' → EqOn ε' ε (Ioc 0 R)) ∧
      let η : ℝ → ℝ := fun s => s * dWithin ε R s / ε s
      ((∀ s ∈ Ioc 0 R, 0 < ε s) ∧ MonotoneOn ε (Ioc 0 R) ∧
        Tendsto η (nhdsWithin 0 (Ioi 0)) (nhds 0) ∧
        (∀ s ∈ Ioo 0 R, s ∉ D → DifferentiableAt ℝ η s ∧
          s * deriv η s + η s ^ 2 - η s - 6 + 6 * (ρ s / meanDensity ρ s) * (η s + 1) = 0) ∧
        (∀ s ∈ Ioc 0 R, 0 ≤ η s ∧ η s ≤ 3) ∧
        ε R = 5 * m / (2 * (η R + 2))) ∧
      (∀ s ∈ Ioo 0 R, s ∉ D →
        HasDerivAt (fun t => meanDensity ρ t * t ^ 5 * Real.sqrt (1 + η t))
          (5 * meanDensity ρ s * s ^ 4 * radauPsi (η s)) s) ∧
      (∀ x ∈ Icc (0 : ℝ) (3 / 5), |radauPsi x - 1| < 1 / 1000) ∧
      (let C := 8 * Real.pi / 3 * ∫ s in (0 : ℝ)..R, ρ s * s ^ 4
       let ψbar := (∫ s in (0 : ℝ)..R, meanDensity ρ s * s ^ 4 * radauPsi (η s)) /
         ∫ s in (0 : ℝ)..R, meanDensity ρ s * s ^ 4
       C / (M * R ^ 2) = 2 / 3 * (1 - 2 / (5 * ψbar) * Real.sqrt (1 + η R)) ∧
       η R = 5 * m / (2 * ε R) - 2 ∧
       ((∀ s ∈ Ioc 0 R, η s ≤ 3 / 5) → |ψbar - 1| < 1 / 1000) ∧
       ((∀ s ∈ Icc 0 R, ρ s = ρ 0) →
         (∀ s ∈ Ioc 0 R, η s = 0) ∧ ε R = 5 * m / 4 ∧ C / (M * R ^ 2) = 2 / 5))

/-- **Poincaré–Wavre barotropic rotation theorem.**
Let $D$ be a connected open set, invariant under rotations about the $x_2$-axis, that contains
the vertical segment between any two of its points on a common vertical line. Write
$s = \sqrt{x_0^2 + x_1^2}$ and $z = x_2$. On $D$ let $\rho > 0$ and $p$ be $C^1$, let the angular
velocity $\omega = \Omega(s, z)$ be $C^1$ as a function of $x$, let $\Phi$ be $C^2$, and assume
the steady Euler equation $\nabla p = \rho g_{\mathrm{eff}}$, where
$g_{\mathrm{eff}} = -\nabla\Phi + \omega^2 (x_0, x_1, 0)$. Then the following are equivalent:
(1) $\partial_z(\omega^2) = 0$ on $D$; (2) $g_{\mathrm{eff}} = -\nabla U$ on $D$ for a function $U$
that is $C^1$ on $D$; (3) $\nabla \times g_{\mathrm{eff}} = 0$ on $D$;
(4) $\nabla\rho \times g_{\mathrm{eff}} = 0$ on $D$; (5) $\nabla\rho \times \nabla p = 0$ on $D$.
In that case $\omega^2 = F(s)$ on $D$ for a function $F$, and for every value $s_0$ that $s$
takes on $D$, $U = \Phi - \int_{s_0}^s F(\sigma) \sigma \, d\sigma$ is such a potential; and every
point of $D$ where $\nabla p \ne 0$ has a neighbourhood in which two points of $D$ have equal $p$
if and only if they have equal $U$, and points of equal $p$ have equal $\rho$.

Sources:
- R. Wavre, *Figures planétaires et géodésie*, Gauthier-Villars, Paris, 1932, Ch. II, §19
  (equivalence of propositions 1° to 4°), pp. 29-31, and §20 ("Les rotations permanentes"), pp.
  31-33 (not read; unverified). -/
public theorem_wanted poincare_wavre_barotropic_rotation_theorem
    (D : Set Point3) (ρ p Φ : Point3 → ℝ) (Ω : ℝ → ℝ → ℝ)
    (hDo : IsOpen D) (hDc : IsConnected D)
    (hDrot : ∀ α : ℝ, ∀ x ∈ D, rotZ α x ∈ D)
    (hDz : ∀ x ∈ D, ∀ y ∈ D, x 0 = y 0 → x 1 = y 1 → ∀ t ∈ Icc (0 : ℝ) 1,
      (![x 0, x 1, (1 - t) * x 2 + t * y 2] : Point3) ∈ D)
    (hρ : ContDiffOn ℝ 1 ρ D) (hρpos : ∀ x ∈ D, 0 < ρ x) (hp : ContDiffOn ℝ 1 p D)
    (hΩ : ContDiffOn ℝ 1 (fun x => Ω (cylR x) (x 2)) D) (hΦ : ContDiffOn ℝ 2 Φ D)
    (hEuler : ∀ x ∈ D, ∀ i : Fin 3, pd i p x =
      ρ x * (-pd i Φ x + Ω (cylR x) (x 2) ^ 2 * (if i = 2 then 0 else x i))) :
    let geff : Point3 → Point3 := fun x i =>
      -pd i Φ x + Ω (cylR x) (x 2) ^ 2 * (if i = 2 then 0 else x i)
    let cyl : Prop := ∀ x ∈ D, deriv (fun z => Ω (cylR x) z ^ 2) (x 2) = 0
    let IsPot : (Point3 → ℝ) → Prop := fun U =>
      ContDiffOn ℝ 1 U D ∧ ∀ x ∈ D, ∀ i : Fin 3, geff x i = -pd i U x
    ((cyl ↔ ∃ U, IsPot U) ∧ (cyl ↔ ∀ x ∈ D, curl3 geff x = 0) ∧
      (cyl ↔ ∀ x ∈ D, cross3 (grad3 ρ x) (geff x) = 0) ∧
      (cyl ↔ ∀ x ∈ D, cross3 (grad3 ρ x) (grad3 p x) = 0)) ∧
    (cyl → ∃ F : ℝ → ℝ, (∀ x ∈ D, Ω (cylR x) (x 2) ^ 2 = F (cylR x)) ∧
      ∀ s₀ ∈ cylR '' D,
        let U : Point3 → ℝ := fun x => Φ x - ∫ σ in s₀..cylR x, F σ * σ
        IsPot U ∧ ∀ x ∈ D, grad3 p x ≠ 0 → ∃ Nb ∈ nhds x, ∀ y ∈ Nb ∩ D, ∀ z ∈ Nb ∩ D,
          (p y = p z ↔ U y = U z) ∧ (p y = p z → ρ y = ρ z))

end

end WantedExt.EarthScience.HydrostaticPlanetaryFiguresRotationWanted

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
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Global tides and geophysical wave theory

Formal target statements for six results of wave theory in rotating, stratified planetary
fluids: the Rossby–Haurwitz exact spherical waves of the barotropic vorticity equation;
Laplace's tidal equations, the Hough reduction and the Hough spectrum; the Matsuno–Gill steady
tropical response to symmetric heating; Taylor's Kelvin-wave reflection and amphidromic points
in
a rotating channel; Booker–Bretherton critical-level attenuation of internal gravity waves; and
Bretherton–Garrett conservation of wave action in moving media.
-/

set_option autoImplicit false

open Filter Set MeasureTheory

namespace WantedExt.EarthScience.GlobalTidesGeophysicalWavesWanted

noncomputable section

/-! ## Rossby–Haurwitz waves -/

-- Iterated derivative.
-- The $n$-th derivative $f^{(n)}$, defined by $f^{(0)} = f$ and $f^{(n+1)} = (f^{(n)})'$.
private def iterDeriv : ℕ → (ℝ → ℝ) → ℝ → ℝ
  | 0, f => f
  | n + 1, f => deriv (iterDeriv n f)

-- Legendre polynomial.
-- The Legendre polynomial given by Rodrigues' formula
-- $P_n(\mu) = \frac{1}{2^n n!} \frac{d^n}{d\mu^n} (\mu^2 - 1)^n$.
private def legendreP (n : ℕ) (μ : ℝ) : ℝ :=
  (1 / ((2 : ℝ) ^ n * (n.factorial : ℝ))) * iterDeriv n (fun s : ℝ => (s ^ 2 - 1) ^ n) μ

-- Associated Legendre function.
-- The associated Legendre function $P_n^m(\mu) = (1 - \mu^2)^{m/2} \frac{d^m}{d\mu^m} P_n(\mu)$
-- (without the Condon–Shortley sign).
private def assocLegendre (n m : ℕ) (μ : ℝ) : ℝ :=
  Real.sqrt (1 - μ ^ 2) ^ m * iterDeriv m (legendreP n) μ

-- Real spherical harmonic.
-- A real spherical harmonic of degree $n$ in longitude $\lambda$ and $\mu = \sin\phi$:
-- $Y(\lambda, \mu) = \sum_{m=0}^{n} (A_m \cos(m \lambda) + B_m \sin(m \lambda)) P_n^m(\mu)$.
private def realSphericalHarmonic (n : ℕ) (A B : ℕ → ℝ) (lam μ : ℝ) : ℝ :=
  ∑ m ∈ Finset.range (n + 1),
    (A m * Real.cos ((m : ℝ) * lam) + B m * Real.sin ((m : ℝ) * lam)) * assocLegendre n m μ

-- Spherical Laplacian.
-- The Laplace–Beltrami operator of the sphere of radius $a$ in coordinates $(\lambda, \mu)$:
-- $\Delta f = a^{-2} (\partial_\mu ((1 - \mu^2) \partial_\mu f) +
-- (1 - \mu^2)^{-1} \partial_\lambda^2 f)$.
private def sphLaplacian (a : ℝ) (f : ℝ → ℝ → ℝ) (lam μ : ℝ) : ℝ :=
  (1 / a ^ 2) * (deriv (fun s => (1 - s ^ 2) * deriv (fun r => f lam r) s) μ +
    deriv (fun l => deriv (fun l' => f l' μ) l) lam / (1 - μ ^ 2))

-- Spherical Jacobian.
-- The Jacobian
-- $J(A, B) = a^{-2} (\partial_\lambda A \, \partial_\mu B - \partial_\mu A \, \partial_\lambda B)$
-- on the sphere of radius $a$.
private def sphJacobian (a : ℝ) (A B : ℝ → ℝ → ℝ) (lam μ : ℝ) : ℝ :=
  (1 / a ^ 2) * (deriv (fun l => A l μ) lam * deriv (fun r => B lam r) μ -
    deriv (fun r => A lam r) μ * deriv (fun l => B l μ) lam)

-- Barotropic vorticity residual.
-- The residual $\partial_t \Delta \psi + J(\psi, \Delta \psi + 2 \Omega \mu)$ of the barotropic
-- vorticity equation for a stream function $\psi(t, \lambda, \mu)$.
private def barotropicVorticityResidual (a Ω : ℝ) (ψ : ℝ → ℝ → ℝ → ℝ) (t lam μ : ℝ) : ℝ :=
  deriv (fun s => sphLaplacian a (ψ s) lam μ) t +
    sphJacobian a (ψ t) (fun l r => sphLaplacian a (ψ t) l r + 2 * Ω * r) lam μ

/-- **Rossby–Haurwitz spherical wave theorem.**
Write $f^{(m)}$ for the $m$-th derivative of $f$, $P_n(\mu) = \frac{1}{2^n n!}
\frac{d^n}{d\mu^n} (\mu^2 - 1)^n$ and $P_n^m(\mu) = (\sqrt{1 - \mu^2})^m P_n^{(m)}(\mu)$. For
coefficients $A_m, B_m \in \mathbb{R}$ put $Y(\lambda, \mu) = \sum_{m=0}^{n} (A_m \cos(m
\lambda) + B_m \sin(m \lambda)) P_n^m(\mu)$. For $a > 0$ put $\Delta f = a^{-2} (\partial_\mu
((1 - \mu^2) \partial_\mu f) + (1 - \mu^2)^{-1} \partial_\lambda^2 f)$ and $J(A, B) = a^{-2}
(\partial_\lambda A\, \partial_\mu B - \partial_\mu A\, \partial_\lambda B)$ for functions of
$(\lambda, \mu)$, and call $\partial_t \Delta \psi + J(\psi, \Delta \psi + 2 \Omega \mu)$ the
vorticity residual of a function $\psi(t, \lambda, \mu)$.
Let $a > 0$, $\Omega > 0$, $\omega_0 \in \mathbb{R}$, $n \ge 1$, $A_m, B_m \in \mathbb{R}$, $N =
n(n+1)$ and $\nu = (N \omega_0 - 2(\Omega + \omega_0))/N$. Then for all $t, \lambda \in
\mathbb{R}$ and $\mu \in (-1, 1)$:
1.  $\Delta Y = -N a^{-2} Y$ and $J(Y, \Delta Y) = 0$ at $(\lambda, \mu)$;
2.  the vorticity residual of $\psi(t, \lambda, \mu) = -a^2 \omega_0 \mu + Y(\lambda - \nu t,
   \mu)$ vanishes at $(t, \lambda, \mu)$;
3.  for every integer $m$ with $1 \le m \le n$, the vorticity residual of $\psi(t, \lambda, \mu)
   = P_n^m(\mu) \cos(m \lambda + 2 \Omega m t / N)$ vanishes at $(t, \lambda, \mu)$.

Sources:
-  B. Haurwitz, The motion of atmospheric disturbances on the spherical earth, *Journal of
  Marine Research* 3(3) (1940), pp. 254–267, Section 2, eq. (11) (not read; unverified).
-  J. Pedlosky, *Geophysical Fluid Dynamics*, 2nd ed., Springer (1987), DOI:
  10.1007/978-1-4612-4650-3, Chapter 3 (Inviscid Shallow-Water Theory), pp. 57–178, Section 3.25
  (not read; unverified).
-  G. K. Vallis, *Atmospheric and Oceanic Fluid Dynamics*, 2nd ed., Cambridge University Press
  (2017), DOI: 10.1017/9781107588417, Chapter 6 (Wave Fundamentals), pp. 215–250, Section 6.4.4
  (not read; unverified). -/
public theorem_wanted rossby_haurwitz_spherical_waves
    (a Ω ω₀ : ℝ) (ha : 0 < a) (hΩ : 0 < Ω) (n : ℕ) (hn : 1 ≤ n) (A B : ℕ → ℝ) :
    let Y := realSphericalHarmonic n A B
    let N : ℝ := (n : ℝ) * ((n : ℝ) + 1)
    let ν : ℝ := (N * ω₀ - 2 * (Ω + ω₀)) / N
    (∀ lam μ : ℝ, μ ∈ Ioo (-1 : ℝ) 1 → sphLaplacian a Y lam μ = -N / a ^ 2 * Y lam μ) ∧
    (∀ lam μ : ℝ, μ ∈ Ioo (-1 : ℝ) 1 → sphJacobian a Y (sphLaplacian a Y) lam μ = 0) ∧
    (∀ t lam μ : ℝ, μ ∈ Ioo (-1 : ℝ) 1 →
      barotropicVorticityResidual a Ω
        (fun s l r => -a ^ 2 * ω₀ * r + Y (l - ν * s) r) t lam μ = 0) ∧
    (∀ m : ℕ, 1 ≤ m → m ≤ n → ∀ t lam μ : ℝ, μ ∈ Ioo (-1 : ℝ) 1 →
      barotropicVorticityResidual a Ω
        (fun s l r => assocLegendre n m r *
          Real.cos ((m : ℝ) * l - (-(2 * Ω * (m : ℝ)) / N) * s)) t lam μ = 0)

/-! ## Laplace tidal equations and the Hough spectrum -/

-- Lamb's parameter.
-- Lamb's parameter $\varepsilon = 4 \Omega^2 a^2 / (g H)$.
private def lambParameter (a Ω g H : ℝ) : ℝ := 4 * Ω ^ 2 * a ^ 2 / (g * H)

-- Tidal normal mode.
-- A normal mode of Laplace's tidal equations with zonal wavenumber $s$ and frequency
-- $\sigma \neq 0$: complex latitude amplitudes $U, V, Z$ of
-- $(u, v, \eta) = \operatorname{Re}((U, V, Z)(\phi) e^{i(s \lambda - \sigma t)})$, of class $C^1$
-- on $-\pi/2 < \phi < \pi/2$, bounded there (regularity at the poles), with $Z \not\equiv 0$,
-- satisfying $-i \sigma U - 2 \Omega \sin\phi \, V = -\frac{g}{a \cos\phi} i s Z$,
-- $-i \sigma V + 2 \Omega \sin\phi \, U = -\frac{g}{a} Z'$, and
-- $-i \sigma Z + \frac{H}{a \cos\phi} (i s U + (V \cos\phi)') = 0$.
private def IsTidalNormalMode (a Ω g H : ℝ) (s : ℤ) (σ : ℝ) (U V Z : ℝ → ℂ) : Prop :=
  σ ≠ 0 ∧
  ContDiffOn ℝ 1 U (Ioo (-(Real.pi / 2)) (Real.pi / 2)) ∧
  ContDiffOn ℝ 1 V (Ioo (-(Real.pi / 2)) (Real.pi / 2)) ∧
  ContDiffOn ℝ 1 Z (Ioo (-(Real.pi / 2)) (Real.pi / 2)) ∧
  (∃ M : ℝ, ∀ φ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2),
    ‖U φ‖ ≤ M ∧ ‖V φ‖ ≤ M ∧ ‖Z φ‖ ≤ M) ∧
  (∃ φ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2), Z φ ≠ 0) ∧
  ∀ φ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2),
    -Complex.I * (σ : ℂ) * U φ - ((2 * Ω * Real.sin φ : ℝ) : ℂ) * V φ =
        -((g / (a * Real.cos φ) : ℝ) : ℂ) * (Complex.I * (s : ℂ)) * Z φ ∧
    -Complex.I * (σ : ℂ) * V φ + ((2 * Ω * Real.sin φ : ℝ) : ℂ) * U φ =
        -((g / a : ℝ) : ℂ) * deriv Z φ ∧
    -Complex.I * (σ : ℂ) * Z φ + ((H / (a * Real.cos φ) : ℝ) : ℂ) *
        (Complex.I * (s : ℂ) * U φ + deriv (fun p => V p * ((Real.cos p : ℝ) : ℂ)) φ) = 0

-- Laplace tidal residual.
-- The residual of Laplace's tidal equation for $Z(\mu)$ with $\nu = \sigma / (2 \Omega)$:
-- $\frac{d}{d\mu} \left(\frac{1 - \mu^2}{\nu^2 - \mu^2} Z'\right) - \frac{1}{\nu^2 - \mu^2}
-- \left(-\frac{s}{\nu} \frac{\nu^2 + \mu^2}{\nu^2 - \mu^2} + \frac{s^2}{1 - \mu^2}\right) Z +
-- \varepsilon Z$.
private def laplaceTidalResidual (s : ℤ) (ν ε : ℝ) (Z : ℝ → ℂ) (μ : ℝ) : ℂ :=
  deriv (fun x => (((1 - x ^ 2) / (ν ^ 2 - x ^ 2) : ℝ) : ℂ) * deriv Z x) μ -
    (((1 / (ν ^ 2 - μ ^ 2)) * (-((s : ℝ) / ν) * (ν ^ 2 + μ ^ 2) / (ν ^ 2 - μ ^ 2) +
      (s : ℝ) ^ 2 / (1 - μ ^ 2)) : ℝ) : ℂ) * Z μ + (ε : ℂ) * Z μ

-- Hough eigenvalue set.
-- The set of $\nu = \sigma / (2 \Omega)$ such that a tidal normal mode of frequency $\sigma$
-- exists.
private def tidalSpectrum (a Ω g H : ℝ) (s : ℤ) : Set ℝ :=
  {ν | ∃ U V Z : ℝ → ℂ, IsTidalNormalMode a Ω g H s (2 * Ω * ν) U V Z}

-- Even part.
-- The even part $(f(\phi) + f(-\phi)) / 2$ of a latitude profile $f$.
private def evenPart (f : ℝ → ℂ) (φ : ℝ) : ℂ := (f φ + f (-φ)) / 2

-- Odd part.
-- The odd part $(f(\phi) - f(-\phi)) / 2$ of a latitude profile $f$.
private def oddPart (f : ℝ → ℂ) (φ : ℝ) : ℂ := (f φ - f (-φ)) / 2

-- Matsuno equatorial roots.
-- For a scaled wavenumber $\hat k > 0$: the roots $\hat\omega \neq 0$ of
-- $\hat\omega^2 - \hat k^2 - \hat k / \hat\omega = 2n + 1$ for $n \ge 1$, the two roots of
-- $\hat\omega^2 - \hat k \hat\omega - 1 = 0$, and the Kelvin root $\hat\omega = \hat k$. For
-- $n = 0$ the first equation is
-- $(\hat\omega + \hat k)(\hat\omega^2 - \hat k \hat\omega - 1) / \hat\omega = 0$; its root
-- $\hat\omega = -\hat k$ belongs to a bounded wave only when it also solves the quadratic, that is,
-- when $\hat k^2 = 1/2$.
private def matsunoRoots (kh : ℝ) : Set ℝ :=
  {w | (w ≠ 0 ∧ ∃ n : ℕ, 1 ≤ n ∧ w ^ 2 - kh ^ 2 - kh / w = 2 * (n : ℝ) + 1) ∨
    w ^ 2 - kh * w - 1 = 0 ∨ w = kh}

/-- **Laplace tidal equations and the Hough spectrum.**
Let $a, g, H > 0$. For $\Omega > 0$, an integer $s$ and $\sigma \in \mathbb{R}$, a tidal normal
mode is a triple $(U, V, Z)$ of functions $\mathbb{R} \to \mathbb{C}$, of class $C^1$ and
bounded on $I = (-\pi/2, \pi/2)$, such that $\sigma \neq 0$, $Z(\phi) \neq 0$ for some $\phi \in
I$, and on $I$: $-i \sigma U - 2 \Omega \sin\phi\, V = -\frac{g}{a \cos\phi}\, i s Z$, $-i
\sigma V + 2 \Omega \sin\phi\, U = -\frac{g}{a} Z'$ and $-i \sigma Z + \frac{H}{a \cos\phi} (i s
U + (V \cos\phi)') = 0$.
Put $\varepsilon = 4 \Omega^2 a^2 / (g H)$. For $\nu \in \mathbb{R}$, the Laplace residual of
$Z$ at $\mu$ is $\frac{d}{d\mu} \left(\frac{1 - \mu^2}{\nu^2 - \mu^2} Z'\right) -
\frac{1}{\nu^2 - \mu^2} \left(-\frac{s}{\nu} \frac{\nu^2 + \mu^2}{\nu^2 - \mu^2} +
\frac{s^2}{1 - \mu^2}\right) Z + \varepsilon Z$. The spectrum $\Sigma(\Omega, s)$ is the set of
$\nu \in \mathbb{R}$ for which a tidal normal mode with $\sigma = 2 \Omega \nu$ exists. Write
$f_e(\phi) = (f(\phi) + f(-\phi))/2$ and $f_o(\phi) = (f(\phi) - f(-\phi))/2$, $P_n(\mu) =
\frac{1}{2^n n!} \frac{d^n}{d\mu^n} (\mu^2 - 1)^n$ and $P_n^m(\mu) = (\sqrt{1 - \mu^2})^m
\frac{d^m}{d\mu^m} P_n(\mu)$. For $\hat k > 0$, the Matsuno set consists of $\hat k$, of the two
roots of $\hat\omega^2 - \hat k \hat\omega - 1 = 0$, and of every $\hat\omega \neq 0$ with
$\hat\omega^2 - \hat k^2 - \hat k / \hat\omega = 2n + 1$ for some integer $n \ge 1$. Then:
1.  if $\Omega > 0$ and $(U, V, Z)$ is a tidal normal mode with frequency $\sigma$, and $\nu =
   \sigma / (2 \Omega)$: the Laplace residual of $\mu \mapsto Z(\arcsin \mu)$ vanishes at every
   $\mu \in (-1, 1)$ with $\mu^2 \neq \nu^2$; if $Z_e(\phi) \neq 0$ for some $\phi \in I$, then
   $(U_e, V_o, Z_e)$ is a tidal normal mode with frequency $\sigma$; and if $Z_o(\phi) \neq 0$
   for some $\phi \in I$, then $(U_o, V_e, Z_o)$ is one;
2.  if $\Omega > 0$, $\sigma \neq 0$, $\nu = \sigma / (2 \Omega)$, $Z_\mu$ is of class $C^2$ and
   bounded on $(-1, 1)$, not identically zero there, with vanishing Laplace residual at every
   $\mu \in (-1, 1)$ with $\mu^2 \neq \nu^2$, and $U, V$ are of class $C^1$ and bounded on $I$
   and satisfy the first two equations above on $I$ with $Z(\phi) = Z_\mu(\sin\phi)$, then $(U,
   V, Z)$ is a tidal normal mode with frequency $\sigma$;
3.  if $n \ge 1$, $n \ge |s|$ and $N = n(n+1)$, then for each sign $\pm$ there are $\Omega_0 >
   0$, functions $\sigma(\Omega)$ and $Z_\Omega$, and tidal normal modes with frequency
   $\sigma(\Omega)$ and third component $\phi \mapsto Z_\Omega(\sin\phi)$ for all $\Omega \in
   (0, \Omega_0)$, such that $\sigma(\Omega) - (\pm \sqrt{g H N}/a - \Omega s / N) = o(\Omega)$
   as $\Omega \to 0^+$ and $Z_\Omega(\mu) \to P_n^{|s|}(\mu)$ as $\Omega \to 0^+$ for every $\mu
   \in (-1, 1)$; and if moreover $s \neq 0$, there are $\Omega_0 > 0$ and a function
   $\nu(\Omega)$ with $\nu(\Omega) \in \Sigma(\Omega, s)$ for all $\Omega \in (0, \Omega_0)$ and
   $\nu(\Omega) \to -s/N$ as $\Omega \to 0^+$ (the third components of these modes do not tend to
   $P_n^{|s|}(\sin\phi)$ in general: for $n = s = 1$, $\nu = -1/2$ and $\varepsilon = 0$ the
   Laplace residual of $\sqrt{1 - \mu^2}$ at $\mu = 0$ is $-16$);
4.  if $s \ge 1$, then for every $\Omega > 0$, $\Sigma(\Omega, s)$ is unbounded above and below,
   meets $(-\delta, 0)$ for every $\delta > 0$, is disjoint from $(0, \delta)$ for some
   $\delta > 0$, and every $c \neq 0$ has a neighborhood that contains no point of
   $\Sigma(\Omega, s)$ other than $c$; there is $\nu_K$ continuous on $(0, \infty)$ with
   $\nu_K(\Omega) > 0$ and $\nu_K(\Omega) \in \Sigma(\Omega, s)$ for every $\Omega > 0$ and
   $\nu_K(\Omega) \sqrt{\varepsilon} / s \to 1$ as $\Omega \to \infty$; and there is $\nu_Y$
   continuous on $(0, \infty)$ with $\nu_Y(\Omega) < 0$ and $\nu_Y(\Omega) \in \Sigma(\Omega,
   s)$ for every $\Omega > 0$ and $\nu_Y(\Omega) \varepsilon^{1/4} \to -1$ as $\Omega \to
   \infty$ (with $\varepsilon$ computed from $\Omega$);
5.  if $\hat k > 0$ and $\Omega_s = (s / \hat k)^2 \sqrt{g H} / (2a)$ for $s \in \mathbb{N}$,
   then for every $w$ in the Matsuno set there are $n, s_0 \in \mathbb{N}$, reals $\nu_s$,
   functions $U_s, V_s, Z_s$ and reals $c_0, \dots, c_{n+1}$, not all zero, such that $(U_s,
   V_s, Z_s)$ is a tidal normal mode at rotation $\Omega_s$, wavenumber $s$ and frequency $2
   \Omega_s \nu_s$ for every $s \ge s_0$, $\nu_s s / \hat k \to w$, and $Z_s(\arcsin(y \hat k /
   s)) \to (\sum_{j=0}^{n+1} c_j y^j) e^{-y^2/2}$ for every $y \in \mathbb{R}$, as $s \to
   \infty$; and if $\nu_s \in \Sigma(\Omega_s, s)$ for all large $s$ and $\nu_s s / \hat k \to
   w$ with $w \neq 0$, then $w$ is in the Matsuno set.

Sources:
-  S. S. Hough, On the application of harmonic analysis to the dynamical theory of the tides.
  Part II. On the general integration of Laplace's dynamical equations, *Philosophical
  Transactions of the Royal Society of London A* 191 (1898), pp. 139–185, Sections 1–5 for items
  1 and 2 and Section 6 for item 3; abstract in *Proceedings of the Royal Society of London* 62
  (1898), pp. 209–210, DOI: 10.1098/rspl.1897.0099 (not read; unverified).
-  M. S. Longuet-Higgins, The eigenfunctions of Laplace's tidal equations over a sphere,
  *Philosophical Transactions of the Royal Society of London A* 262(1132) (1968), pp. 511–607,
  DOI: 10.1098/rsta.1968.0003, Sections 2–3, pp. 512–518, for items 1 and 2; Sections 6–7, pp.
  534–547, for item 3; Sections 4–10, pp. 518–565, for item 4; Section 8, pp. 547–556, for item
  5 (not read; unverified).
-  T. Matsuno, Quasi-geostrophic motions in the equatorial area, *Journal of the Meteorological
  Society of Japan* 44(1) (1966), pp. 25–43, DOI: 10.2151/jmsj1965.44.1_25, Section 3, eqs.
  (8)–(12), for item 5 (not read; unverified).
-  A. E. Gill, *Atmosphere-Ocean Dynamics*, Academic Press (1982), Chapter 11 (The Tropics), pp.
  429–491, DOI: 10.1016/S0074-6142(08)60036-4, Section 11.4 for items 1 and 2, and Sections
  11.5–11.6, pp. 435–447, for item 5 (not read; unverified). -/
public theorem_wanted laplace_tidal_equations_hough_spectrum
    (a g H : ℝ) (ha : 0 < a) (hg : 0 < g) (hH : 0 < H) :
    -- (i) reduction and parity
    (∀ (Ω : ℝ) (s : ℤ) (σ : ℝ) (U V Z : ℝ → ℂ), 0 < Ω →
      IsTidalNormalMode a Ω g H s σ U V Z →
        (∀ μ ∈ Ioo (-1 : ℝ) 1, μ ^ 2 ≠ (σ / (2 * Ω)) ^ 2 →
          laplaceTidalResidual s (σ / (2 * Ω)) (lambParameter a Ω g H)
            (fun x => Z (Real.arcsin x)) μ = 0) ∧
        ((∃ φ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2), evenPart Z φ ≠ 0) →
          IsTidalNormalMode a Ω g H s σ (evenPart U) (oddPart V) (evenPart Z)) ∧
        ((∃ φ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2), oddPart Z φ ≠ 0) →
          IsTidalNormalMode a Ω g H s σ (oddPart U) (evenPart V) (oddPart Z))) ∧
    (∀ (Ω : ℝ) (s : ℤ) (σ : ℝ) (Zμ : ℝ → ℂ) (U V : ℝ → ℂ), 0 < Ω → σ ≠ 0 →
      ContDiffOn ℝ 2 Zμ (Ioo (-1) 1) →
      (∃ M : ℝ, ∀ μ ∈ Ioo (-1 : ℝ) 1, ‖Zμ μ‖ ≤ M) →
      (∃ μ ∈ Ioo (-1 : ℝ) 1, Zμ μ ≠ 0) →
      (∀ μ ∈ Ioo (-1 : ℝ) 1, μ ^ 2 ≠ (σ / (2 * Ω)) ^ 2 →
        laplaceTidalResidual s (σ / (2 * Ω)) (lambParameter a Ω g H) Zμ μ = 0) →
      ContDiffOn ℝ 1 U (Ioo (-(Real.pi / 2)) (Real.pi / 2)) →
      ContDiffOn ℝ 1 V (Ioo (-(Real.pi / 2)) (Real.pi / 2)) →
      (∃ M : ℝ, ∀ φ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2), ‖U φ‖ ≤ M ∧ ‖V φ‖ ≤ M) →
      (∀ φ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2),
        -Complex.I * (σ : ℂ) * U φ - ((2 * Ω * Real.sin φ : ℝ) : ℂ) * V φ =
          -((g / (a * Real.cos φ) : ℝ) : ℂ) * (Complex.I * (s : ℂ)) * Zμ (Real.sin φ) ∧
        -Complex.I * (σ : ℂ) * V φ + ((2 * Ω * Real.sin φ : ℝ) : ℂ) * U φ =
          -((g / a : ℝ) : ℂ) * deriv (fun p => Zμ (Real.sin p)) φ) →
      IsTidalNormalMode a Ω g H s σ U V (fun φ => Zμ (Real.sin φ))) ∧
    -- (ii) weak-rotation limit
    (∀ (s : ℤ) (n : ℕ), (s.natAbs : ℕ) ≤ n → 1 ≤ n →
      let N : ℝ := (n : ℝ) * ((n : ℝ) + 1)
      (∀ sgn : ℝ, (sgn = 1 ∨ sgn = -1) →
        ∃ Ω₀ > 0, ∃ σ : ℝ → ℝ, ∃ Zf : ℝ → ℝ → ℂ, ∃ Uf Vf : ℝ → ℝ → ℂ,
          (∀ Ω ∈ Ioo 0 Ω₀,
            IsTidalNormalMode a Ω g H s (σ Ω) (Uf Ω) (Vf Ω) (fun φ => Zf Ω (Real.sin φ))) ∧
          Asymptotics.IsLittleO (nhdsWithin 0 (Ioi 0))
            (fun Ω => σ Ω - (sgn * Real.sqrt (g * H * N) / a - Ω * (s : ℝ) / N)) (fun Ω => Ω) ∧
          ∀ μ ∈ Ioo (-1 : ℝ) 1, Tendsto (fun Ω => Zf Ω μ) (nhdsWithin 0 (Ioi 0))
            (nhds ((assocLegendre n s.natAbs μ : ℝ) : ℂ))) ∧
      (s ≠ 0 →
        ∃ Ω₀ > 0, ∃ ν : ℝ → ℝ, (∀ Ω ∈ Ioo 0 Ω₀, ν Ω ∈ tidalSpectrum a Ω g H s) ∧
          Tendsto ν (nhdsWithin 0 (Ioi 0)) (nhds (-(s : ℝ) / N)))) ∧
    -- (iii) spectral classification
    (∀ (s : ℕ), 1 ≤ s →
      (∀ Ω > 0,
        (∀ R : ℝ, ∃ ν ∈ tidalSpectrum a Ω g H s, R < ν) ∧
        (∀ R : ℝ, ∃ ν ∈ tidalSpectrum a Ω g H s, ν < R) ∧
        (∀ δ > 0, ∃ ν ∈ tidalSpectrum a Ω g H s, -δ < ν ∧ ν < 0) ∧
        (∃ δ > 0, ∀ ν ∈ tidalSpectrum a Ω g H s, 0 < ν → δ ≤ ν) ∧
        (∀ c : ℝ, c ≠ 0 → ∃ δ > 0, ∀ ν ∈ tidalSpectrum a Ω g H s,
          |ν - c| < δ → ν = c)) ∧
      (∃ νK : ℝ → ℝ, ContinuousOn νK (Ioi 0) ∧
        (∀ Ω > 0, 0 < νK Ω ∧ νK Ω ∈ tidalSpectrum a Ω g H s) ∧
        Tendsto (fun Ω => νK Ω * Real.sqrt (lambParameter a Ω g H) / (s : ℝ)) atTop
          (nhds 1)) ∧
      (∃ νY : ℝ → ℝ, ContinuousOn νY (Ioi 0) ∧
        (∀ Ω > 0, νY Ω < 0 ∧ νY Ω ∈ tidalSpectrum a Ω g H s) ∧
        Tendsto (fun Ω => νY Ω * lambParameter a Ω g H ^ ((1 : ℝ) / 4)) atTop
          (nhds (-1)))) ∧
    -- (iv) equatorial trapping
    (∀ kh : ℝ, 0 < kh →
      let Ωs : ℕ → ℝ := fun s => ((s : ℝ) / kh) ^ 2 * Real.sqrt (g * H) / (2 * a)
      (∀ w ∈ matsunoRoots kh, ∃ n : ℕ, ∃ s₀ : ℕ, ∃ ν : ℕ → ℝ, ∃ U V Z : ℕ → ℝ → ℂ,
        (∀ s : ℕ, s₀ ≤ s →
          IsTidalNormalMode a (Ωs s) g H s (2 * Ωs s * ν s) (U s) (V s) (Z s)) ∧
        Tendsto (fun s : ℕ => ν s * ((s : ℝ) / kh)) atTop (nhds w) ∧
        ∃ c : Fin (n + 2) → ℝ, c ≠ 0 ∧ ∀ y : ℝ,
          Tendsto (fun s : ℕ => Z s (Real.arcsin (y * kh / (s : ℝ)))) atTop
            (nhds (((∑ j : Fin (n + 2), c j * y ^ (j : ℕ)) * Real.exp (-(y ^ 2) / 2) : ℝ) :
              ℂ))) ∧
      (∀ (ν : ℕ → ℝ) (w : ℝ), w ≠ 0 →
        (∀ᶠ s : ℕ in atTop, ν s ∈ tidalSpectrum a (Ωs s) g H s) →
        Tendsto (fun s : ℕ => ν s * ((s : ℝ) / kh)) atTop (nhds w) →
        w ∈ matsunoRoots kh))

/-! ## Matsuno–Gill tropical response -/

-- Gill Kelvin amplitude.
-- The Kelvin amplitude $q_0(x) = -\int_{-\infty}^{x} e^{-\varepsilon (x - x')} F(x') \, dx'$.
private def gillKelvinAmp (ε : ℝ) (F : ℝ → ℝ) (x : ℝ) : ℝ :=
  -∫ x' in Iic x, Real.exp (-ε * (x - x')) * F x'

-- Gill Rossby amplitude.
-- The Rossby amplitude $q_2(x) = -\int_{x}^{\infty} e^{-3 \varepsilon (x' - x)} F(x') \, dx'$.
private def gillRossbyAmp (ε : ℝ) (F : ℝ → ℝ) (x : ℝ) : ℝ :=
  -∫ x' in Ici x, Real.exp (-3 * ε * (x' - x)) * F x'

-- Gill zonal velocity.
-- The zonal velocity $u = \frac{1}{2} q_0 e^{-y^2/4} + \frac{1}{2} q_2 (y^2 - 3) e^{-y^2/4}$.
private def gillU (ε : ℝ) (F : ℝ → ℝ) (x y : ℝ) : ℝ :=
  (1 / 2) * gillKelvinAmp ε F x * Real.exp (-(y ^ 2) / 4) +
    (1 / 2) * gillRossbyAmp ε F x * (y ^ 2 - 3) * Real.exp (-(y ^ 2) / 4)

-- Gill pressure.
-- The pressure $p = \frac{1}{2} q_0 e^{-y^2/4} + \frac{1}{2} q_2 (y^2 + 1) e^{-y^2/4}$.
private def gillP (ε : ℝ) (F : ℝ → ℝ) (x y : ℝ) : ℝ :=
  (1 / 2) * gillKelvinAmp ε F x * Real.exp (-(y ^ 2) / 4) +
    (1 / 2) * gillRossbyAmp ε F x * (y ^ 2 + 1) * Real.exp (-(y ^ 2) / 4)

-- Gill meridional velocity.
-- The meridional velocity $v = (F + 4 \varepsilon q_2) y e^{-y^2/4}$.
private def gillV (ε : ℝ) (F : ℝ → ℝ) (x y : ℝ) : ℝ :=
  (F x + 4 * ε * gillRossbyAmp ε F x) * y * Real.exp (-(y ^ 2) / 4)

-- Steady equatorial long-wave system.
-- The steady damped long-wave equatorial system with heating $Q = F(x) e^{-y^2/4}$ holds at
-- $(x, y)$: $\varepsilon u - \frac{1}{2} y v = -\partial_x p$, $\frac{1}{2} y u = -\partial_y p$,
-- and $\varepsilon p + \partial_x u + \partial_y v = -Q$.
private def IsGillSolutionAt (ε : ℝ) (F : ℝ → ℝ) (u v p : ℝ → ℝ → ℝ) (x y : ℝ) : Prop :=
  ε * u x y - (1 / 2) * y * v x y = -deriv (fun s => p s y) x ∧
  (1 / 2) * y * u x y = -deriv (fun r => p x r) y ∧
  ε * p x y + deriv (fun s => u s y) x + deriv (fun r => v x r) y =
    -(F x * Real.exp (-(y ^ 2) / 4))

/-- **Matsuno–Gill tropical response theorem.**
Let $\varepsilon > 0$, $L > 0$ and $F$ continuous with $F(x) = 0$ for $x \notin [-L, L]$. Put
$q_0(x) = -\int_{-\infty}^{x} e^{-\varepsilon (x - x')} F(x')\, dx'$, $q_2(x) =
-\int_{x}^{\infty} e^{-3 \varepsilon (x' - x)} F(x')\, dx'$, and $u(x, y) = \frac{1}{2} q_0(x)
e^{-y^2/4} + \frac{1}{2} q_2(x) (y^2 - 3) e^{-y^2/4}$, $p(x, y) = \frac{1}{2} q_0(x)
e^{-y^2/4} + \frac{1}{2} q_2(x) (y^2 + 1) e^{-y^2/4}$, $v(x, y) = (F(x) + 4 \varepsilon q_2(x))
y e^{-y^2/4}$. A triple $(\tilde u, \tilde v, \tilde p)$ solves the steady long-wave system at
$(x, y)$ if there $\varepsilon \tilde u - \frac{1}{2} y \tilde v = -\partial_x \tilde p$,
$\frac{1}{2} y \tilde u = -\partial_y \tilde p$ and $\varepsilon \tilde p + \partial_x \tilde
u + \partial_y \tilde v = -F(x) e^{-y^2/4}$. Then:
1.  $(u, v, p)$ solves the system at every $(x, y)$, $|u|, |v|, |p|$ are bounded on
   $\mathbb{R}^2$, and for every $y$, $u(x, y)$, $v(x, y)$ and $p(x, y)$ tend to $0$ as $|x| \to
   \infty$;
2.  every triple of jointly $C^1$ functions that solves the system at every point, is bounded,
   and tends to $0$ as $|x| \to \infty$ for every $y$, equals $(u, v, p)$;
3.  $\varepsilon q_0 + q_0' = -F$ and $3 \varepsilon q_2 - q_2' = -F$ on $\mathbb{R}$;
4.  for $x > L$, $q_2(x) = 0$ and $q_0(x) = q_0(L) e^{-\varepsilon (x - L)}$; for $x < -L$,
   $q_0(x) = 0$ and $q_2(x) = q_2(-L) e^{3 \varepsilon (x + L)}$;
5.  if $F \ge 0$ and $F(x) \neq 0$ for some $x$, then $u(x, 0) < 0$ for every $x > L$ and
   $u(x, 0) > 0$ for every $x < -L$.

Sources:
-  A. E. Gill, Some simple solutions for heat-induced tropical circulation, *Quarterly Journal
  of the Royal Meteorological Society* 106(449) (1980), pp. 447–462, DOI: 10.1256/smsqj.44904,
  Section 2, eq. (2.12), p. 450, for the long-wave approximation in the setup (read first-hand
  at this locator).
-  A. E. Gill, Some simple solutions for heat-induced tropical circulation, *Quarterly Journal
  of the Royal Meteorological Society* 106(449) (1980), pp. 447–462, DOI: 10.1256/smsqj.44904,
  Section 2, eqs. (2.6), (2.8) and (2.11), p. 450, and Sections 3–4, eqs. (3.1)–(4.5), pp.
  451–455, for items 1 to 5 (not read; unverified).
-  T. Matsuno, Quasi-geostrophic motions in the equatorial area, *Journal of the Meteorological
  Society of Japan* 44(1) (1966), pp. 25–43, DOI: 10.2151/jmsj1965.44.1_25, Section 3 (not read;
  unverified).
-  A. E. Gill, *Atmosphere-Ocean Dynamics*, Academic Press (1982), Chapter 11 (The Tropics), pp.
  429–491, DOI: 10.1016/S0074-6142(08)60036-4, Section 11.12 (not read; unverified).
-  G. K. Vallis, *Atmospheric and Oceanic Fluid Dynamics*, 2nd ed., Cambridge University Press
  (2017), DOI: 10.1017/9781107588417, Chapter 8 (Linear Dynamics at Low Latitudes), pp. 297–334,
  Section 8.4 (not read; unverified). -/
public theorem_wanted matsuno_gill_tropical_response
    (ε L : ℝ) (F : ℝ → ℝ) (hε : 0 < ε) (hL : 0 < L) (hF : Continuous F)
    (hsupp : ∀ x, x ∉ Icc (-L) L → F x = 0) :
    (∀ x y : ℝ, IsGillSolutionAt ε F (gillU ε F) (gillV ε F) (gillP ε F) x y) ∧
    (∃ M : ℝ, ∀ x y : ℝ, |gillU ε F x y| ≤ M ∧ |gillV ε F x y| ≤ M ∧ |gillP ε F x y| ≤ M) ∧
    (∀ y : ℝ, Tendsto (fun x => gillU ε F x y) (cocompact ℝ) (nhds 0) ∧
      Tendsto (fun x => gillV ε F x y) (cocompact ℝ) (nhds 0) ∧
      Tendsto (fun x => gillP ε F x y) (cocompact ℝ) (nhds 0)) ∧
    (∀ u v p : ℝ → ℝ → ℝ,
      ContDiff ℝ 1 (fun q : ℝ × ℝ => u q.1 q.2) →
      ContDiff ℝ 1 (fun q : ℝ × ℝ => v q.1 q.2) →
      ContDiff ℝ 1 (fun q : ℝ × ℝ => p q.1 q.2) →
      (∀ x y, IsGillSolutionAt ε F u v p x y) →
      (∃ M : ℝ, ∀ x y : ℝ, |u x y| ≤ M ∧ |v x y| ≤ M ∧ |p x y| ≤ M) →
      (∀ y : ℝ, Tendsto (fun x => u x y) (cocompact ℝ) (nhds 0) ∧
        Tendsto (fun x => v x y) (cocompact ℝ) (nhds 0) ∧
        Tendsto (fun x => p x y) (cocompact ℝ) (nhds 0)) →
      u = gillU ε F ∧ v = gillV ε F ∧ p = gillP ε F) ∧
    (∀ x : ℝ, ε * gillKelvinAmp ε F x + deriv (gillKelvinAmp ε F) x = -F x ∧
      3 * ε * gillRossbyAmp ε F x - deriv (gillRossbyAmp ε F) x = -F x) ∧
    (∀ x : ℝ, L < x → gillRossbyAmp ε F x = 0 ∧
      gillKelvinAmp ε F x = gillKelvinAmp ε F L * Real.exp (-ε * (x - L))) ∧
    (∀ x : ℝ, x < -L → gillKelvinAmp ε F x = 0 ∧
      gillRossbyAmp ε F x = gillRossbyAmp ε F (-L) * Real.exp (3 * ε * (x + L))) ∧
    ((∀ x, 0 ≤ F x) → (∃ x, F x ≠ 0) →
      (∀ x : ℝ, L < x → gillU ε F x 0 < 0) ∧ (∀ x : ℝ, x < -L → 0 < gillU ε F x 0))

/-! ## Taylor's Kelvin-wave reflection -/

-- Poincaré decay rate.
-- The decay rate $\kappa_n = (n^2 \pi^2 / b^2 - (\sigma^2 - f^2) / c^2)^{1/2}$ of the $n$-th
-- Poincaré channel mode.
private def poincareDecay (f c b σ : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt ((n : ℝ) ^ 2 * Real.pi ^ 2 / b ^ 2 - (σ ^ 2 - f ^ 2) / c ^ 2)

-- Evanescent Poincaré channel mode.
-- The evanescent Poincaré channel mode, $n \ge 1$:
-- $\eta_n = e^{-\kappa_n x} (\cos(n \pi y / b) -
-- i \frac{f \kappa_n b}{\sigma n \pi} \sin(n \pi y / b))$.
private def poincareChannelMode (f c b σ : ℝ) (n : ℕ) (x y : ℝ) : ℂ :=
  (Real.exp (-poincareDecay f c b σ n * x) : ℂ) *
    ((Real.cos ((n : ℝ) * Real.pi * y / b) : ℂ) -
      Complex.I * ((f * poincareDecay f c b σ n * b / (σ * (n : ℝ) * Real.pi) *
        Real.sin ((n : ℝ) * Real.pi * y / b) : ℝ) : ℂ))

-- Two-Kelvin superposition.
-- The superposition $A e^{-f(b - y)/c} e^{-ikx} + R A e^{-f y / c} e^{ikx}$ of an incident and a
-- reflected Kelvin wave, with $k = \sigma / c$.
private def kelvinPair (f c b σ : ℝ) (A R : ℂ) (x y : ℝ) : ℂ :=
  A * (Real.exp (-f * (b - y) / c) : ℂ) * Complex.exp (-Complex.I * ((σ / c * x : ℝ) : ℂ)) +
    R * A * (Real.exp (-f * y / c) : ℂ) * Complex.exp (Complex.I * ((σ / c * x : ℝ) : ℂ))

-- Taylor's channel field.
-- Taylor's field $\eta$: the two-Kelvin superposition plus $\sum_{n \ge 1} a_n \eta_n$ (the
-- coefficient sequence is indexed from zero, so its $m$-th entry multiplies the mode
-- $\eta_{m+1}$).
private def taylorField (f c b σ : ℝ) (A R : ℂ) (a : ℕ → ℂ) (x y : ℝ) : ℂ :=
  kelvinPair f c b σ A R x y + ∑' m : ℕ, a m * poincareChannelMode f c b σ (m + 1) x y

-- Channel tide.
-- $(u, v, \eta)$ is a time-harmonic ($e^{-i \sigma t}$) solution of the linear rotating
-- shallow-water equations in the channel $x > 0$, $0 < y < b$ with walls $v = 0$ at $y = 0, b$
-- and, at the closed end, $u \to 0$ as $x$ decreases to $0$, both for each $0 < y < b$ and in
-- $L^2(0, b)$: $-i \sigma u - f v = -g \partial_x \eta$,
-- $-i \sigma v + f u = -g \partial_y \eta$, and
-- $-i \sigma \eta + H (\partial_x u + \partial_y v) = 0$.
private def IsChannelTide (f g H b σ : ℝ) (u v η : ℝ → ℝ → ℂ) : Prop :=
  (∀ x > 0, ∀ y ∈ Ioo 0 b,
    -Complex.I * (σ : ℂ) * u x y - (f : ℂ) * v x y = -(g : ℂ) * deriv (fun s => η s y) x ∧
    -Complex.I * (σ : ℂ) * v x y + (f : ℂ) * u x y = -(g : ℂ) * deriv (fun r => η x r) y ∧
    -Complex.I * (σ : ℂ) * η x y +
      (H : ℂ) * (deriv (fun s => u s y) x + deriv (fun r => v x r) y) = 0) ∧
  (∀ x > 0, ContinuousOn (v x) (Icc 0 b) ∧ v x 0 = 0 ∧ v x b = 0) ∧
  (∀ y ∈ Ioo 0 b, Tendsto (fun x => u x y) (nhdsWithin 0 (Ioi 0)) (nhds 0)) ∧
  Tendsto (fun x => ∫ y in (0 : ℝ)..b, ‖u x y‖ ^ 2) (nhdsWithin 0 (Ioi 0)) (nhds 0)

-- Jacobian of a complex field.
-- The real Jacobian $\operatorname{Im}(\overline{\partial_x \eta} \, \partial_y \eta)$ of a
-- complex field at a point; at a zero of a smooth field, a nonzero Jacobian means that the zero is
-- nondegenerate (the phase winds once around it).
private def complexFieldJacobian (η : ℝ → ℝ → ℂ) (x y : ℝ) : ℝ :=
  (starRingEnd ℂ (deriv (fun s => η s y) x) * deriv (fun r => η x r) y).im

/-- **Taylor's Kelvin-wave reflection and amphidromic-point theorem.**
Let $f, g, H, b, \sigma > 0$ with $\sigma \neq f$ and $\sigma^2 < f^2 + \pi^2 g H / b^2$, let $A
\in \mathbb{C}$ with $A \neq 0$, $c = \sqrt{g H}$ and $k = \sigma / c$. For $n \ge 1$ put
$\kappa_n = (n^2 \pi^2 / b^2 - (\sigma^2 - f^2) / c^2)^{1/2}$ and $\eta_n(x, y) = e^{-\kappa_n
x} (\cos(n \pi y / b) - i \frac{f \kappa_n b}{\sigma n \pi} \sin(n \pi y / b))$. For $R \in
\mathbb{C}$ and $a : \mathbb{N} \to \mathbb{C}$ put $K_R(x, y) = A e^{-f (b - y)/c} e^{-i k x} +
R A e^{-f y / c} e^{i k x}$ and $\eta_{R, a} = K_R + \sum_{m \ge 0} a_m \eta_{m+1}$. A triple
$(u, v, \eta)$ of complex functions of $(x, y)$ is a channel tide if for all $x > 0$ and $y \in
(0, b)$: $-i \sigma u - f v = -g \partial_x \eta$, $-i \sigma v + f u = -g \partial_y \eta$ and
$-i \sigma \eta + H (\partial_x u + \partial_y v) = 0$; for every $x > 0$, $v(x, \cdot)$ is
continuous on $[0, b]$ with $v(x, 0) = v(x, b) = 0$; and, as $x \to 0^+$, $u(x, y) \to 0$ for
every $y \in (0, b)$ and $\int_0^b |u(x, y)|^2\, dy \to 0$. For a complex function $\zeta$ put
$j_\zeta = \operatorname{Im}(\overline{\partial_x \zeta}\, \partial_y \zeta)$. Then:
1.  there are $R$, $a$ with $\sum_m |a_m|^2 < \infty$, and $u, v$ such that $(u, v, \eta_{R,
   a})$ is a channel tide;
2.  for all $R$, $a$ with $\sum_m |a_m|^2 < \infty$ and $u, v$ such that $(u, v, \eta_{R, a})$
   is a channel tide, with $x_0 = (\pi - \arg R) c / (2 \sigma)$ and $x_m = x_0 + m \pi c /
   \sigma$ for $m \in \mathbb{Z}$: $|R| = 1$; there is $C$ with $|\eta_{R, a}(x, y) - K_R(x, y)|
   \le C e^{-\kappa_1 x}$ for all $x \ge 1$ and $y \in [0, b]$; for $x > 0$ and $y \in [0, b]$,
   $K_R(x, y) = 0$ if and only if $y = b/2$ and $x = x_m$ for some $m \in \mathbb{Z}$;
   $j_{K_R}(x_m, b/2) \neq 0$ whenever $x_m > 0$; and there are $C$ and $X_*$ such that for
   every $m$ with $x_m > X_*$ there is a point $(x, y)$ with $\eta_{R, a}(x, y) = 0$,
   $j_{\eta_{R, a}}(x, y) \neq 0$ and $|x - x_m| + |y - b/2| \le C e^{-\kappa_1 x_m}$.

**The first form of this question.** At the closed end it asked only that $u(x, y) \to 0$ for
every $y \in (0, b)$. This says nothing about $u$ near the corners of the end wall, so energy may
still enter or leave there, and it does not justify $|R| = 1$. The limit of $\int_0^b |u(x,
y)|^2\, dy$ is added for this reason. It belongs to the definition of a channel tide, so part 1
asks for more than in the first form: a solution that meets this condition too. Both parts are
open.

Sources:
-  G. I. Taylor, Tidal oscillations in gulfs and rectangular basins, *Proceedings of the London
  Mathematical Society* s2-20(1) (1922), pp. 148–181, DOI: 10.1112/plms/s2-20.1.148, Sections
  2–5, pp. 151–168 (not read; unverified).
-  M. C. Hendershott and A. Speranza, Co-oscillating tides in long, narrow bays; the Taylor
  problem revisited, *Deep-Sea Research* 18(10) (1971), pp. 959–980, DOI:
  10.1016/0011-7471(71)90002-7, Section 2, pp. 960–965 (not read; unverified).
-  A. E. Gill, *Atmosphere-Ocean Dynamics*, Academic Press (1982), Chapter 10 (Effects of Side
  Boundaries), pp. 371–428, DOI: 10.1016/S0074-6142(08)60035-2, Section 10.5 (not read;
  unverified).
-  J. Pedlosky, *Waves in the Ocean and Atmosphere*, Springer (2003), DOI:
  10.1007/978-3-662-05131-3, Section 3.9 (not read; unverified). -/
public theorem_wanted taylor_kelvin_wave_reflection_amphidromic
    (f g H b σ : ℝ) (A : ℂ) (hf : 0 < f) (hg : 0 < g) (hH : 0 < H) (hb : 0 < b)
    (hσ : 0 < σ) (hσf : σ ≠ f) (hA : A ≠ 0)
    (hsub : σ ^ 2 < f ^ 2 + Real.pi ^ 2 * (g * H) / b ^ 2) :
    let c := Real.sqrt (g * H)
    (∃ (R : ℂ) (a : ℕ → ℂ) (u v : ℝ → ℝ → ℂ), Summable (fun m => ‖a m‖ ^ 2) ∧
      IsChannelTide f g H b σ u v (taylorField f c b σ A R a)) ∧
    ∀ (R : ℂ) (a : ℕ → ℂ) (u v : ℝ → ℝ → ℂ), Summable (fun m => ‖a m‖ ^ 2) →
      IsChannelTide f g H b σ u v (taylorField f c b σ A R a) →
      let x₀ := (Real.pi - Complex.arg R) * c / (2 * σ)
      ‖R‖ = 1 ∧
      (∃ C : ℝ, ∀ x ≥ 1, ∀ y ∈ Icc 0 b,
        ‖taylorField f c b σ A R a x y - kelvinPair f c b σ A R x y‖ ≤
          C * Real.exp (-poincareDecay f c b σ 1 * x)) ∧
      (∀ x > 0, ∀ y ∈ Icc 0 b, kelvinPair f c b σ A R x y = 0 ↔
        y = b / 2 ∧ ∃ m : ℤ, x = x₀ + (m : ℝ) * Real.pi * c / σ) ∧
      (∀ m : ℤ, 0 < x₀ + (m : ℝ) * Real.pi * c / σ →
        complexFieldJacobian (kelvinPair f c b σ A R) (x₀ + (m : ℝ) * Real.pi * c / σ)
          (b / 2) ≠ 0) ∧
      (∃ C X : ℝ, ∀ m : ℤ, X < x₀ + (m : ℝ) * Real.pi * c / σ →
        ∃ x y : ℝ, taylorField f c b σ A R a x y = 0 ∧
          complexFieldJacobian (taylorField f c b σ A R a) x y ≠ 0 ∧
          |x - (x₀ + (m : ℝ) * Real.pi * c / σ)| + |y - b / 2| ≤
            C * Real.exp (-poincareDecay f c b σ 1 * (x₀ + (m : ℝ) * Real.pi * c / σ)))

/-! ## Booker–Bretherton critical level -/

-- Taylor–Goldstein residual.
-- The Taylor–Goldstein residual with complex phase speed $c$:
-- $\hat w'' + \left(\frac{N^2}{(U - c)^2} - \frac{U''}{U - c} - k^2\right) \hat w$.
private def taylorGoldsteinResidual (U N2 : ℝ → ℝ) (k : ℝ) (c : ℂ) (w : ℝ → ℂ) (z : ℝ) : ℂ :=
  deriv (deriv w) z +
    ((N2 z : ℂ) / ((U z : ℂ) - c) ^ 2 -
      ((deriv (deriv U) z : ℝ) : ℂ) / ((U z : ℂ) - c) -
      (k : ℂ) ^ 2) * w z

-- Wave momentum flux.
-- The phase-averaged momentum flux
-- $\tau = -\frac{\rho_0}{2k} \operatorname{Im}(\overline{\hat w} \, \hat w')$.
private def momentumFlux (ρ₀ k : ℝ) (w : ℝ → ℂ) (z : ℝ) : ℝ :=
  -(ρ₀ / (2 * k)) * (starRingEnd ℂ (w z) * deriv w z).im

/-- **Booker–Bretherton critical-level attenuation theorem.**
For real functions $U, N^2$, a real $k$ and $c \in \mathbb{C}$, the Taylor–Goldstein residual of
$\hat w : \mathbb{R} \to \mathbb{C}$ at $z$ is $\hat w'' + (N^2/(U - c)^2 - U''/(U - c) - k^2)
\hat w$, and the momentum flux is $\tau(z) = -\frac{\rho_0}{2k} \operatorname{Im}(\overline{\hat
w(z)}\, \hat w'(z))$. Let $\rho_0 > 0$, $k > 0$ and $c \in \mathbb{R}$. Then:
1.  for all $a, b$ and $\hat w$ such that $U \neq c$ on $(a, b)$, $U$ and $\hat w$ are of class
   $C^2$ on $(a, b)$ and the residual of $\hat w$ with phase speed $c$ vanishes on $(a, b)$,
   $\tau$ takes the same value at any two points of $(a, b)$;
2.  let $z_c \in \mathbb{R}$, $r > 0$, $U$ and $N^2$ real-analytic on $(z_c - r, z_c + r)$, $U(z_c)
   = c$, $U(z) \neq c$ for every other $z \in (z_c - r, z_c + r)$, $U'(z_c) \neq 0$,
   $N^2(z_c)/U'(z_c)^2 > 1/4$ and $\mu = (N^2(z_c)/U'(z_c)^2 - 1/4)^{1/2}$; let $\varphi :
   \mathbb{R} \to \mathbb{C}$ be analytic at $z_c$ with $\varphi(z_c) \neq 0$, $e \in \{1, -1\}$, $K
   \in \mathbb{C}$, and $\hat w(z) = (z - z_c)^{1/2 + i e \mu} \varphi(z)$ on $(z_c, z_c + r)$ and
   $\hat w(z) = K (z_c - z)^{1/2 + i e \mu} \varphi(z)$ on $(z_c - r, z_c)$ (principal complex
   powers of positive reals), with vanishing residual (phase speed $c$) at every $z \neq z_c$ in
   $(z_c - r, z_c + r)$; assume there are $\delta_0 > 0$ and functions $\hat w_\delta$ for $\delta
   \in (0, \delta_0)$, of class $C^2$ on $(z_c - r, z_c + r)$ with vanishing residual for phase
   speed $c + i \delta$ there, such that $\hat w_\delta(z) \to \hat w(z)$ as $\delta \to 0^+$ for
   every $z \neq z_c$ in $(z_c - r, z_c + r)$. Then for $z_- \in (z_c - r, z_c)$ and $z_+ \in (z_c,
   z_c + r)$, with $E_\pm = (c - U(z_\pm)) \tau(z_\pm)$: $E_- > 0$ if and only if $E_+ > 0$, and
   $E_- \neq 0$; if $E_- > 0$ then $|\tau(z_+)| = e^{-2 \pi \mu} |\tau(z_-)|$ and $|\hat w(z_c + h)|
   / |\hat w(z_c - h)| \to e^{-\pi \mu}$ as $h \to 0^+$; if $E_- < 0$ then $|\tau(z_-)| = e^{-2 \pi
   \mu} |\tau(z_+)|$ and $|\hat w(z_c - h)| / |\hat w(z_c + h)| \to e^{-\pi \mu}$ as $h \to 0^+$.

Sources:
-  J. R. Booker and F. P. Bretherton, The critical layer for internal gravity waves in a shear
  flow, *Journal of Fluid Mechanics* 27(3) (1967), pp. 513–539, DOI: 10.1017/S0022112067000515,
  Section 2, eqs. (2.11)–(2.19), pp. 516–521 (not read; unverified).
-  A. Eliassen and E. Palm, On the transfer of energy in stationary mountain waves, *Geofysiske
  Publikasjoner* 22(3) (1961), pp. 1–23, Section 4 (not read; unverified).
-  J. Pedlosky, *Waves in the Ocean and Atmosphere*, Springer (2003), DOI:
  10.1007/978-3-662-05131-3, Section 9.5 (not read; unverified). -/
public theorem_wanted booker_bretherton_critical_level_attenuation
    (U N2 : ℝ → ℝ) (ρ₀ k c : ℝ) (hρ : 0 < ρ₀) (hk : 0 < k) :
    (∀ (a b : ℝ) (w : ℝ → ℂ), (∀ z ∈ Ioo a b, U z ≠ c) →
      ContDiffOn ℝ 2 U (Ioo a b) → ContDiffOn ℝ 2 w (Ioo a b) →
      (∀ z ∈ Ioo a b, taylorGoldsteinResidual U N2 k c w z = 0) →
      ∀ z₁ ∈ Ioo a b, ∀ z₂ ∈ Ioo a b, momentumFlux ρ₀ k w z₁ = momentumFlux ρ₀ k w z₂) ∧
    (∀ (zc r : ℝ) (w : ℝ → ℂ) (φ : ℝ → ℂ) (e : ℝ) (K : ℂ), 0 < r →
      AnalyticOnNhd ℝ U (Ioo (zc - r) (zc + r)) →
      AnalyticOnNhd ℝ N2 (Ioo (zc - r) (zc + r)) →
      U zc = c → (∀ z ∈ Ioo (zc - r) (zc + r), z ≠ zc → U z ≠ c) →
      deriv U zc ≠ 0 → 1 / 4 < N2 zc / deriv U zc ^ 2 →
      let μ := Real.sqrt (N2 zc / deriv U zc ^ 2 - 1 / 4)
      AnalyticAt ℝ φ zc → φ zc ≠ 0 → (e = 1 ∨ e = -1) →
      (∀ z ∈ Ioo zc (zc + r),
        w z = ((z - zc : ℝ) : ℂ) ^ ((1 / 2 : ℂ) + (e * μ : ℝ) * Complex.I) * φ z) →
      (∀ z ∈ Ioo (zc - r) zc,
        w z = K * ((zc - z : ℝ) : ℂ) ^ ((1 / 2 : ℂ) + (e * μ : ℝ) * Complex.I) * φ z) →
      (∀ z ∈ Ioo (zc - r) (zc + r), z ≠ zc → taylorGoldsteinResidual U N2 k c w z = 0) →
      (∃ wδ : ℝ → ℝ → ℂ, ∃ δ₀ > 0, (∀ δ ∈ Ioo 0 δ₀,
          ContDiffOn ℝ 2 (wδ δ) (Ioo (zc - r) (zc + r)) ∧
          ∀ z ∈ Ioo (zc - r) (zc + r),
            taylorGoldsteinResidual U N2 k ((c : ℂ) + (δ : ℂ) * Complex.I) (wδ δ) z = 0) ∧
        ∀ z ∈ Ioo (zc - r) (zc + r), z ≠ zc →
          Tendsto (fun δ => wδ δ z) (nhdsWithin 0 (Ioi 0)) (nhds (w z))) →
      ∀ zm ∈ Ioo (zc - r) zc, ∀ zp ∈ Ioo zc (zc + r),
        let Em := (c - U zm) * momentumFlux ρ₀ k w zm
        let Ep := (c - U zp) * momentumFlux ρ₀ k w zp
        (0 < Em ↔ 0 < Ep) ∧ Em ≠ 0 ∧
        (0 < Em → |momentumFlux ρ₀ k w zp| = Real.exp (-2 * Real.pi * μ) *
            |momentumFlux ρ₀ k w zm| ∧
          Tendsto (fun h => ‖w (zc + h)‖ / ‖w (zc - h)‖) (nhdsWithin 0 (Ioi 0))
            (nhds (Real.exp (-Real.pi * μ)))) ∧
        (Em < 0 → |momentumFlux ρ₀ k w zm| = Real.exp (-2 * Real.pi * μ) *
            |momentumFlux ρ₀ k w zp| ∧
          Tendsto (fun h => ‖w (zc - h)‖ / ‖w (zc + h)‖) (nhdsWithin 0 (Ioi 0))
            (nhds (Real.exp (-Real.pi * μ)))))

/-! ## Bretherton–Garrett wave action -/

-- Partial derivative.
-- The partial derivative $\partial f / \partial x_i$ of $f : \mathbb{R}^d \to \mathbb{R}$.
private def pderiv {d : ℕ} (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) (i : Fin d) : ℝ :=
  deriv (fun s : ℝ => f (Function.update x i s)) (x i)

-- Dot product.
-- The dot product $k \cdot U = \sum_i k_i U_i$.
private def dot {d : ℕ} (k U : Fin d → ℝ) : ℝ := ∑ i, k i * U i

/-- **Bretherton–Garrett wave-action conservation theorem.**
For $d \in \mathbb{N}$, write $\partial_i f(x)$ for the derivative of $s \mapsto f(x_1, \dots,
x_{i-1}, s, x_{i+1}, \dots, x_d)$ at $s = x_i$, and $k \cdot U = \sum_i k_i U_i$. Let $\theta(t,
x)$ be jointly of class $C^2$, $\mathrm{a}(t, x)$ jointly of class $C^1$, $\hat G(\hat\omega, k,
x, t)$ jointly of class $C^2$, $\hat W(k, x, t)$ jointly of class $C^2$, and $U(x, t) \in
\mathbb{R}^d$ with every component jointly of class $C^2$, such that for all $k, x, t$: $\hat
G(\hat W(k, x, t), k, x, t) = 0$, $\partial_{\hat\omega} \hat G(\hat W(k, x, t), k, x, t) \neq
0$ and $\hat W(k, x, t) \neq 0$. Put $k(t, x) = (\partial_i \theta(t, \cdot)(x))_i$, $\omega(t,
x) = -\partial_t \theta(t, x)$, $\Omega(k, x, t) = k \cdot U(x, t) + \hat W(k, x, t)$, $c_g(k,
x, t) = (\partial_{k_i} \Omega(k, x, t))_i$, $\hat\omega = \omega - k \cdot U$, $G_\omega =
\partial_{\hat\omega} \hat G(\hat\omega, k, x, t)$, $G_{k_i} = \partial_{k_i} \hat G(\hat\omega,
k, x, t)$ and $\mathcal{A} = G_\omega \mathrm{a}^2$, all at $(t, x)$ with $k = k(t, x)$ and
$\omega = \omega(t, x)$. Assume $\omega(t, x) = \Omega(k(t, x), x, t)$ and $\partial_t
\mathcal{A} - \sum_i \partial_i ((-U_i G_\omega + G_{k_i}) \mathrm{a}^2) = 0$ for all $t, x$.
Then for all $t, x$:
1.  $\mathcal{A} = (\hat\omega G_\omega \mathrm{a}^2 - \hat G(\hat\omega, k, x, t) \mathrm{a}^2)
   / \hat\omega$;
2.  $\partial_t k_i + \partial_i \omega = 0$ for every $i$;
3.  $\partial_t \mathcal{A} + \sum_i \partial_i (c_{g,i}(k(t, \cdot), \cdot, t) \mathcal{A}) =
   0$;
4.  for every $X : \mathbb{R} \to \mathbb{R}^d$ with differentiable components and $X'(t) =
   c_g(k(t, X(t)), X(t), t)$ for all $t$: $\frac{d}{dt} k_i(t, X(t)) = -\partial_{x_i}
   \Omega(k(t, X(t)), x, t)|_{x = X(t)}$ for all $t, i$; $\frac{d}{dt} \omega(t, X(t)) =
   \partial_s \Omega(k(t, X(t)), X(t), s)|_{s = t}$ for all $t$; and if $\hat W(k, x, t)$ and
   $U(x, t)$ do not depend on $t$, then $\omega(t, X(t))$ does not depend on $t$.

Sources:
-  F. P. Bretherton and C. J. R. Garrett, Wavetrains in inhomogeneous moving media, *Proceedings
  of the Royal Society of London A* 302(1471) (1968), pp. 529–554, DOI: 10.1098/rspa.1968.0034,
  pp. 529–554 (not read; unverified).
-  G. B. Whitham, A general approach to linear and non-linear dispersive waves using a
  Lagrangian, *Journal of Fluid Mechanics* 22(2) (1965), pp. 273–283, DOI:
  10.1017/S0022112065000745, pp. 273–283 (not read; unverified). -/
public theorem_wanted bretherton_garrett_wave_action_conservation
    {d : ℕ} (θ : ℝ → (Fin d → ℝ) → ℝ) (amp : ℝ → (Fin d → ℝ) → ℝ)
    (Ghat : ℝ → (Fin d → ℝ) → (Fin d → ℝ) → ℝ → ℝ)
    (What : (Fin d → ℝ) → (Fin d → ℝ) → ℝ → ℝ) (Umean : (Fin d → ℝ) → ℝ → Fin d → ℝ)
    (hθ : ContDiff ℝ 2 (fun p : ℝ × (Fin d → ℝ) => θ p.1 p.2))
    (hamp : ContDiff ℝ 1 (fun p : ℝ × (Fin d → ℝ) => amp p.1 p.2))
    (hG : ContDiff ℝ 2
      (fun p : ℝ × (Fin d → ℝ) × (Fin d → ℝ) × ℝ => Ghat p.1 p.2.1 p.2.2.1 p.2.2.2))
    (hW : ContDiff ℝ 2 (fun p : (Fin d → ℝ) × (Fin d → ℝ) × ℝ => What p.1 p.2.1 p.2.2))
    (hU : ∀ i, ContDiff ℝ 2 (fun p : (Fin d → ℝ) × ℝ => Umean p.1 p.2 i))
    (hbranch : ∀ k x t, Ghat (What k x t) k x t = 0)
    (hGω : ∀ k x t, deriv (fun w => Ghat w k x t) (What k x t) ≠ 0)
    (hWne : ∀ k x t, What k x t ≠ 0) :
    let kf : ℝ → (Fin d → ℝ) → Fin d → ℝ := fun t x i => pderiv (θ t) x i
    let ωf : ℝ → (Fin d → ℝ) → ℝ := fun t x => -deriv (fun s => θ s x) t
    let Ω : (Fin d → ℝ) → (Fin d → ℝ) → ℝ → ℝ := fun k x t => dot k (Umean x t) + What k x t
    let cg : (Fin d → ℝ) → (Fin d → ℝ) → ℝ → Fin d → ℝ :=
      fun k x t i => pderiv (fun k' => Ω k' x t) k i
    let Gω : ℝ → (Fin d → ℝ) → ℝ := fun t x =>
      deriv (fun w => Ghat w (kf t x) x t) (ωf t x - dot (kf t x) (Umean x t))
    let Gk : ℝ → (Fin d → ℝ) → Fin d → ℝ := fun t x i =>
      pderiv (fun k' => Ghat (ωf t x - dot (kf t x) (Umean x t)) k' x t) (kf t x) i
    let 𝒜 : ℝ → (Fin d → ℝ) → ℝ := fun t x => Gω t x * amp t x ^ 2
    (∀ t x, ωf t x = Ω (kf t x) x t) →
    (∀ t x, deriv (fun s => 𝒜 s x) t -
        ∑ i, pderiv (fun y => (-(Umean y t i) * Gω t y + Gk t y i) * amp t y ^ 2) x i = 0) →
    (∀ t x, 𝒜 t x =
        ((ωf t x - dot (kf t x) (Umean x t)) * Gω t x * amp t x ^ 2 -
          Ghat (ωf t x - dot (kf t x) (Umean x t)) (kf t x) x t * amp t x ^ 2) /
        (ωf t x - dot (kf t x) (Umean x t))) ∧
    (∀ t x i, deriv (fun s => kf s x i) t + pderiv (ωf t) x i = 0) ∧
    (∀ t x, deriv (fun s => 𝒜 s x) t +
        ∑ i, pderiv (fun y => cg (kf t y) y t i * 𝒜 t y) x i = 0) ∧
    (∀ X : ℝ → Fin d → ℝ, (∀ i, Differentiable ℝ (fun t => X t i)) →
      (∀ t i, deriv (fun s => X s i) t = cg (kf t (X t)) (X t) t i) →
      (∀ t i, deriv (fun s => kf s (X s) i) t = -pderiv (fun y => Ω (kf t (X t)) y t) (X t) i) ∧
      (∀ t, deriv (fun s => ωf s (X s)) t = deriv (fun s => Ω (kf t (X t)) (X t) s) t) ∧
      ((∀ k x t t', What k x t = What k x t' ∧ Umean x t = Umean x t') →
        ∀ t t', ωf t (X t) = ωf t' (X t')))

end

end WantedExt.EarthScience.GlobalTidesGeophysicalWavesWanted

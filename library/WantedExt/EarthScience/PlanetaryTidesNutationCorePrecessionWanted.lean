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
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fin.VecNotation

/-!
# Planetary tides, nutation and core precession

Formal target statements for two results on the deformation and free rotation
of planets:

1. Love numbers of a spherically symmetric elastic planet, Kelvin's closed form
   for the homogeneous incompressible sphere, and the Maxwell viscoelastic
   normal-mode expansion (Wu–Peltier).
2. Euler's free nutation, the Poincaré–Hough Chandler wobble and Free Core
   Nutation of a rigid mantle with a fluid core, and Love's elastic lengthening
   of the Chandler period.

Space is modelled as coordinate vectors `Fin 3 → ℝ` with the Euclidean norm
written out explicitly. The helper definitions are private to this module.
-/

set_option autoImplicit false

open Filter Set

namespace WantedExt.EarthScience.PlanetaryTidesNutationCorePrecessionWanted

noncomputable section

-- Points x = (x_0, x_1, x_2) of three-dimensional space.
private abbrev Point3 : Type := Fin 3 → ℝ

-- Euclidean norm |x| = sqrt(x_0^2 + x_1^2 + x_2^2).
private def euclidNorm (x : Point3) : ℝ := Real.sqrt (∑ i : Fin 3, x i ^ 2)

-- Dot product x · y = sum of x_i y_i.
private def dot3 (x y : Point3) : ℝ := ∑ i : Fin 3, x i * y i

-- Unit sphere S^2 = {ξ : |ξ| = 1}.
private def unitSphere : Set Point3 := {ξ | euclidNorm ξ = 1}

-- Partial derivative: d/dt f(x + t e_i) at t = 0.
private def pd (i : Fin 3) (f : Point3 → ℝ) (x : Point3) : ℝ :=
  deriv (fun t : ℝ => f (x + t • Pi.single i (1 : ℝ))) 0

-- Gradient vector.
private def grad3 (f : Point3 → ℝ) (x : Point3) : Point3 := fun i => pd i f x

-- Laplacian: sum of the second partial derivatives ∂_i ∂_i f.
private def laplacian3 (f : Point3 → ℝ) (x : Point3) : ℝ := ∑ i : Fin 3, pd i (pd i f) x

-- f is harmonic on U: C^2 near every point of U with zero Laplacian there.
private def IsHarmonicOn (f : Point3 → ℝ) (U : Set Point3) : Prop :=
  ∀ x ∈ U, ContDiffAt ℝ 2 f x ∧ laplacian3 f x = 0

-- Solid harmonic of degree n: C^2, harmonic on all of space, positively homogeneous of
-- degree n.
private def IsSolidHarmonic (n : ℕ) (P : Point3 → ℝ) : Prop :=
  ContDiff ℝ 2 P ∧ (∀ x, laplacian3 P x = 0) ∧ ∀ (t : ℝ) (x : Point3), 0 < t →
    P (t • x) = t ^ n * P x

-- Surface gradient on the unit sphere: ∇P(ξ) - (ξ · ∇P(ξ)) ξ.
private def surfaceGrad (P : Point3 → ℝ) (ξ : Point3) : Point3 :=
  grad3 P ξ - dot3 ξ (grad3 P ξ) • ξ

-- Orthogonal linear maps (reflections included).
private def IsOrthogonalMap (Q : Point3 →ₗ[ℝ] Point3) : Prop :=
  ∀ x, euclidNorm (Q x) = euclidNorm x

-- Static surface response of a spherically symmetric, isotropic, linear planet to degree-n
-- forcing given by solid harmonics (see the statement below).
private structure SphericalLinearResponse (n : ℕ) where
  radial : (Point3 → ℝ) → Point3 → ℝ
  potential : (Point3 → ℝ) → Point3 → ℝ
  horizontal : (Point3 → ℝ) → Point3 → Point3
  linear : ∀ (c : ℝ) (P₁ P₂ : Point3 → ℝ), IsSolidHarmonic n P₁ → IsSolidHarmonic n P₂ →
    ∀ ξ ∈ unitSphere,
      radial (fun x => c * P₁ x + P₂ x) ξ = c * radial P₁ ξ + radial P₂ ξ ∧
      potential (fun x => c * P₁ x + P₂ x) ξ = c * potential P₁ ξ + potential P₂ ξ ∧
      horizontal (fun x => c * P₁ x + P₂ x) ξ = c • horizontal P₁ ξ + horizontal P₂ ξ
  equivariant : ∀ (Q : Point3 →ₗ[ℝ] Point3) (P : Point3 → ℝ), IsOrthogonalMap Q →
    IsSolidHarmonic n P → ∀ ξ ∈ unitSphere,
      radial (fun x => P (Q x)) ξ = radial P (Q ξ) ∧
      potential (fun x => P (Q x)) ξ = potential P (Q ξ) ∧
      Q (horizontal (fun x => P (Q x)) ξ) = horizontal P (Q ξ)
  tangent : ∀ P : Point3 → ℝ, IsSolidHarmonic n P → ∀ ξ ∈ unitSphere,
    dot3 (horizontal P ξ) ξ = 0

-- Kelvin's static problem for a homogeneous incompressible elastic sphere
-- (see the statement below).
private def IsKelvinSphereSolution (G ρ μ a : ℝ) (n : ℕ) (P : Point3 → ℝ)
    (u : Point3 → Point3) (pE φi φo : Point3 → ℝ) : Prop :=
  let g := 4 / 3 * Real.pi * G * ρ * a
  let W : Point3 → ℝ := fun x => P x / a ^ n
  let ur : Point3 → ℝ := fun x => dot3 (u x) x / a
  let dr : (Point3 → ℝ) → Point3 → ℝ := fun f x => dot3 (grad3 f x) x / euclidNorm x
  ContDiff ℝ 2 u ∧ ContDiff ℝ 1 pE ∧ ContDiff ℝ 2 φi ∧
  ContDiffOn ℝ 2 φo {x | a / 2 < euclidNorm x} ∧
  IsHarmonicOn φi {x | euclidNorm x < a} ∧ IsHarmonicOn φo {x | a < euclidNorm x} ∧
  (∃ C R₀ : ℝ, ∀ x, R₀ ≤ euclidNorm x → |φo x| ≤ C / euclidNorm x) ∧
  (∀ x, euclidNorm x < a →
    ∑ i : Fin 3, pd i (fun y => u y i) x = 0 ∧
    ∀ i : Fin 3, μ * laplacian3 (fun y => u y i) x - pd i pE x +
      ρ * pd i (fun y => W y + φi y) x = 0) ∧
  ∀ x, euclidNorm x = a →
    φi x = φo x ∧ dr φo x - dr φi x = -4 * Real.pi * G * ρ * ur x ∧
    ∀ i : Fin 3, ∑ j : Fin 3,
      ((if i = j then -(pE x - ρ * g * ur x) else 0) +
        μ * (pd j (fun y => u y i) x + pd i (fun y => u y j) x)) * (x j / a) = 0

-- Kelvin's degree-2 radial Love number (5/2)/(1 + 19μ/(2ρga)), g = (4/3)πGρa.
private def kelvinH2 (G ρ μ a : ℝ) : ℝ :=
  (5 / 2) / (1 + 19 * μ / (2 * ρ * (4 / 3 * Real.pi * G * ρ * a) * a))

-- Kelvin's degree-2 potential Love number (3/2)/(1 + 19μ/(2ρga)).
private def kelvinK2 (G ρ μ a : ℝ) : ℝ :=
  (3 / 2) / (1 + 19 * μ / (2 * ρ * (4 / 3 * Real.pi * G * ρ * a) * a))

-- Laplace-domain Maxwell rigidity μ s / (s + μ/ν).
private def maxwellRigidity (μ ν s : ℝ) : ℝ := μ * s / (s + μ / ν)

/-- **Kelvin–Love tidal Love numbers and Wu–Peltier viscoelastic normal modes.**
Let $G, \rho, \mu, \nu, a > 0$, $g = \frac{4}{3}\pi G\rho a$ and $\tilde\mu = 19\mu/(2\rho g a)$.
A degree-$n$ forcing is given by a solid harmonic $P$ of degree $n$ ($C^2$, harmonic on
$\mathbb{R}^3$ and positively homogeneous of degree $n$); on the unit sphere $S^2$,
$P = W_n Y_n$.
1. Let $n \ge 2$ and $g_s > 0$, and take any spherically symmetric isotropic linear surface
   response: maps sending each such $P$ to a radial displacement, a deformation potential and a
   horizontal displacement on $S^2$ that are linear in $P$, equivariant under all orthogonal
   maps (reflections included), and whose horizontal displacement is tangent to $S^2$. Then
   there are $h_n, k_n, l_n$, independent of $P$, such that at every $\xi \in S^2$ the radial
   displacement is $h_n P(\xi)/g_s$, the potential is $k_n P(\xi)$ and the horizontal
   displacement is $(l_n/g_s) \nabla_1 P(\xi)$, where
   $\nabla_1 P(\xi) = \nabla P(\xi) - (\xi \cdot \nabla P(\xi))\xi$.
2. Let $P$ have degree $2$ and $W = P/a^2$. Kelvin's static problem for the homogeneous
   incompressible elastic sphere $|x| \le a$ of density $\rho$ and rigidity $\mu$ asks for a
   $C^2$ displacement $u$, a $C^1$ pressure increment $p_E$, a $C^2$ potential $\varphi_i$ and a
   potential $\varphi_o$ that is $C^2$ on $|x| > a/2$, with $\nabla \cdot u = 0$ and
   $\mu \Delta u - \nabla p_E + \rho \nabla(W + \varphi_i) = 0$ in $|x| < a$; $\varphi_i$
   harmonic in $|x| < a$; $\varphi_o$ harmonic in $|x| > a$ with
   $|\varphi_o(x)| \le C/|x|$ for all large $|x|$ (for some $C$); and on $|x| = a$, with
   $u_r = u \cdot x/a$ and $\partial_r f = \nabla f \cdot x/|x|$: $\varphi_i = \varphi_o$,
   $\partial_r \varphi_o - \partial_r \varphi_i = -4\pi G\rho u_r$, and
   $(-(p_E - \rho g u_r) I + \mu(\nabla u + \nabla u^T)) x/a = 0$. This problem has a solution
   with $u_r = h_2 W/g$ and $\varphi_o = k_2 W$ on $|x| = a$, and every solution satisfies these
   two equalities up to added terms $b \cdot x$ and $c \cdot x$ ($b, c \in \mathbb{R}^3$),
   where $h_2 = (5/2)/(1 + \tilde\mu)$ and $k_2 = (3/2)/(1 + \tilde\mu) = (3/5) h_2$; as
   $\mu \to 0^+$, $h_2 \to 5/2$ and $k_2 \to 3/2$.
3. Maxwell rheology: replacing $\mu$ by $\mu(s) = \mu s/(s + \mu/\nu)$ gives, for $s > 0$,
   $k_2(s) = (3/2)(s + \mu/\nu)/((1 + \tilde\mu)s + \mu/\nu) = k_2^E + r_1/(s + s_1)$, where
   $k_2^E = (3/2)/(1 + \tilde\mu)$, $s_1 = \mu/(\nu(1 + \tilde\mu))$ and
   $r_1 = (3/2)(\tilde\mu/(1 + \tilde\mu)) s_1$, and
   $\int_0^\infty e^{-st} r_1 e^{-s_1 t} \, dt = r_1/(s + s_1)$; the denominator
   $(1 + \tilde\mu)s + \mu/\nu$ vanishes only at $s = -s_1$; $k_2(s) \to 3/2$ as $s \to 0^+$,
   $k_2^E + r_1/s_1 = 3/2$, and $k_2(s) \to k_2^E$ as $s \to \infty$. Moreover, for distinct
   $s_0, \ldots, s_{J-1} > 0$ and any real polynomial $N$ of degree at most $J$, the function
   $k(s) = N(s)/\prod_j (s + s_j)$ satisfies, for some $k^E$ and $r_j$:
   $k(s) = k^E + \sum_j r_j/(s + s_j)$ for $s \notin \{-s_j\}$, $k(s) \to k^E$ as
   $s \to \infty$, $k(0) = k^E + \sum_j r_j/s_j$, and
   $\int_0^\infty e^{-st} \sum_j r_j e^{-s_j t} \, dt = \sum_j r_j/(s + s_j)$ for $s \ge 0$.

Sources:
- W. Thomson (Lord Kelvin), On the rigidity of the earth, *Philosophical Transactions of the
  Royal Society of London* 153 (1863), pp. 573-582,
  [DOI:10.1098/rstl.1863.0027](https://doi.org/10.1098/rstl.1863.0027), credited through A. E.
  H. Love, *Some Problems of Geodynamics*, Cambridge University Press, 1911, Ch. IV, §54, from
  p. 49 (not read; unverified).
- A. E. H. Love, The yielding of the earth to disturbing forces, *Proceedings of the Royal
  Society of London, Series A* 82 (1909), pp. 73-88,
  [DOI:10.1098/rspa.1909.0008](https://doi.org/10.1098/rspa.1909.0008), credited through A. E.
  H. Love, *Some Problems of Geodynamics*, Cambridge University Press, 1911, Ch. IV, §59, eqs.
  (2) to (4), pp. 52-53 (not read; unverified).
- V. Dehant and P. M. Mathews, *Precession, Nutation and Wobble of the Earth*, Cambridge
  University Press, 2015, chapter "Deformable Earth – Love numbers", pp. 210-256,
  [DOI:10.1017/cbo9781316136133.007](https://doi.org/10.1017/cbo9781316136133.007) (not read;
  unverified).
- W. R. Peltier, *The impulse response of a Maxwell Earth*, Reviews of Geophysics 12(4) (1974),
  pp. 649-669, [DOI:10.1029/RG012i004p00649](https://doi.org/10.1029/RG012i004p00649), Section 3
  (viscoelastic normal-mode relaxation expansion, item 3) (not read; unverified). -/
public theorem_wanted kelvin_love_tidal_and_wu_peltier_gia_numbers
    (G ρ μ ν a : ℝ) (hG : 0 < G) (hρ : 0 < ρ) (hμ : 0 < μ) (hν : 0 < ν) (ha : 0 < a) :
    let g := 4 / 3 * Real.pi * G * ρ * a
    let μt := 19 * μ / (2 * ρ * g * a)
    (∀ (n : ℕ) (gs : ℝ), 2 ≤ n → 0 < gs → ∀ resp : SphericalLinearResponse n,
      ∃ h k l : ℝ, ∀ P : Point3 → ℝ, IsSolidHarmonic n P → ∀ ξ ∈ unitSphere,
        resp.radial P ξ = h * P ξ / gs ∧ resp.potential P ξ = k * P ξ ∧
        resp.horizontal P ξ = (l / gs) • surfaceGrad P ξ) ∧
    (∀ P : Point3 → ℝ, IsSolidHarmonic 2 P →
      (∃ u pE φi φo, IsKelvinSphereSolution G ρ μ a 2 P u pE φi φo ∧
        ∀ x, euclidNorm x = a →
          dot3 (u x) x / a = kelvinH2 G ρ μ a * (P x / a ^ 2) / g ∧
          φo x = kelvinK2 G ρ μ a * (P x / a ^ 2)) ∧
      ∀ u pE φi φo, IsKelvinSphereSolution G ρ μ a 2 P u pE φi φo →
        ∃ b c : Point3, ∀ x, euclidNorm x = a →
          dot3 (u x) x / a = kelvinH2 G ρ μ a * (P x / a ^ 2) / g + dot3 b x ∧
          φo x = kelvinK2 G ρ μ a * (P x / a ^ 2) + dot3 c x) ∧
    kelvinH2 G ρ μ a = (5 / 2) / (1 + μt) ∧ kelvinK2 G ρ μ a = (3 / 2) / (1 + μt) ∧
    kelvinK2 G ρ μ a = 3 / 5 * kelvinH2 G ρ μ a ∧
    Tendsto (fun m => kelvinH2 G ρ m a) (nhdsWithin 0 (Ioi 0)) (nhds (5 / 2)) ∧
    Tendsto (fun m => kelvinK2 G ρ m a) (nhdsWithin 0 (Ioi 0)) (nhds (3 / 2)) ∧
    (let kE := (3 / 2) / (1 + μt)
     let s₁ := μ / (ν * (1 + μt))
     let r₁ := 3 / 2 * (μt / (1 + μt)) * s₁
     (∀ s : ℝ, 0 < s →
        kelvinK2 G ρ (maxwellRigidity μ ν s) a =
          3 / 2 * (s + μ / ν) / ((1 + μt) * s + μ / ν) ∧
        kelvinK2 G ρ (maxwellRigidity μ ν s) a = kE + r₁ / (s + s₁) ∧
        (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * (r₁ * Real.exp (-s₁ * t))) =
          r₁ / (s + s₁)) ∧
     (∀ s : ℝ, (1 + μt) * s + μ / ν = 0 ↔ s = -s₁) ∧
     Tendsto (fun s => kelvinK2 G ρ (maxwellRigidity μ ν s) a)
       (nhdsWithin 0 (Ioi 0)) (nhds (3 / 2)) ∧
     kE + r₁ / s₁ = 3 / 2 ∧
     Tendsto (fun s => kelvinK2 G ρ (maxwellRigidity μ ν s) a) atTop (nhds kE)) ∧
    ∀ (J : ℕ) (sj : Fin J → ℝ) (cN : Fin (J + 1) → ℝ),
      Function.Injective sj → (∀ j, 0 < sj j) →
      let kfun : ℝ → ℝ := fun s =>
        (∑ i : Fin (J + 1), cN i * s ^ (i : ℕ)) / ∏ j : Fin J, (s + sj j)
      ∃ (kE : ℝ) (r : Fin J → ℝ),
        (∀ s : ℝ, (∀ j, s ≠ -sj j) → kfun s = kE + ∑ j : Fin J, r j / (s + sj j)) ∧
        Tendsto kfun atTop (nhds kE) ∧
        kfun 0 = kE + ∑ j : Fin J, r j / sj j ∧
        ∀ s : ℝ, 0 ≤ s →
          (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) *
              ∑ j : Fin J, r j * Real.exp (-sj j * t)) =
            ∑ j : Fin J, r j / (s + sj j)

-- Torque-free Euler equations of a rigid body with principal moments (A, A, C).
private def IsEulerFreeRotation (A C : ℝ) (ω : ℝ → Point3) : Prop :=
  ∀ t : ℝ, HasDerivAt (fun s => ω s 0) (-(C - A) / A * ω t 1 * ω t 2) t ∧
    HasDerivAt (fun s => ω s 1) ((C - A) / A * ω t 0 * ω t 2) t ∧
    HasDerivAt (fun s => ω s 2) 0 t

-- Linearized Poincaré equations for the mantle wobble m and the core wobble m_f.
private def IsPoincareCoreLinearized (A C Af Cf Ω : ℝ) (m mf : ℝ → ℂ) : Prop :=
  ∀ t : ℝ, DifferentiableAt ℝ m t ∧ DifferentiableAt ℝ mf t ∧
    (A : ℂ) * deriv m t + (Af : ℂ) * deriv mf t +
        Complex.I * (Ω : ℂ) * (((A - C : ℝ) : ℂ) * m t + (Af : ℂ) * mf t) = 0 ∧
    (Af : ℂ) * (deriv m t + deriv mf t) + Complex.I * (Ω : ℂ) * (Cf : ℂ) * mf t = 0

-- λ is a free normal-mode angular frequency of the Poincaré system.
private def IsPoincareModeFreq (A C Af Cf Ω lam : ℝ) : Prop :=
  ∃ α β : ℂ, (α ≠ 0 ∨ β ≠ 0) ∧
    IsPoincareCoreLinearized A C Af Cf Ω
      (fun t => α * Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ)))
      (fun t => β * Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ)))

-- Linearized Liouville equation of an elastic planet without fluid core.
private def IsElasticWobble (A C κ Ω : ℝ) (m : ℝ → ℂ) : Prop :=
  ∀ t : ℝ, DifferentiableAt ℝ m t ∧
    ((A + κ : ℝ) : ℂ) * deriv m t +
      Complex.I * (Ω : ℂ) * (((A - C + κ : ℝ) : ℂ) * m t) = 0

/-- **Poincaré–Hough–Love core precession, Chandler wobble and FCN theorem.**
Frequencies are angular, in the planet frame, positive prograde.
1. Euler: let $0 < A < C$ and let $\omega(t)$ solve the torque-free Euler equations
   $A\omega_0' + (C - A)\omega_1\omega_2 = 0$, $A\omega_1' - (C - A)\omega_0\omega_2 = 0$,
   $C\omega_2' = 0$ of a rigid body with principal moments $(A, A, C)$, with
   $\omega_2(0) = \Omega$. Then, with $\sigma_E = ((C - A)/A)\Omega$, for all $t$:
   $\omega_2(t) = \Omega$,
   $\omega_0(t) = \omega_0(0)\cos(\sigma_E t) - \omega_1(0)\sin(\sigma_E t)$ and
   $\omega_1(t) = \omega_0(0)\sin(\sigma_E t) + \omega_1(0)\cos(\sigma_E t)$.
2. Poincaré–Hough: let $A_m, A_f > 0$ (mantle and fluid-core equatorial moments) and
   $\Omega \ne 0$. For $C, C_f$ put $A = A_m + A_f$, $e = (C - A)/A$ and
   $e_f = (C_f - A_f)/A_f$. A normal-mode frequency is a real $\lambda$ for which
   $(m, m_f) = (\alpha, \beta) e^{i\lambda t}$ with $(\alpha, \beta) \ne (0, 0)$ solves the
   linearized system $A m' + A_f m_f' + i\Omega((A - C) m + A_f m_f) = 0$,
   $A_f(m' + m_f') + i\Omega C_f m_f = 0$. There are $K$ and $\delta > 0$ such that whenever
   $0 < e < \delta$ and $0 < e_f < \delta$ there are exactly two normal-mode frequencies
   $\sigma_{\mathrm{CW}} \ne \sigma_{\mathrm{FCN}}$, and
   $|\sigma_{\mathrm{CW}} - (A/A_m) e \Omega| \le K|\Omega|(e^2 + e_f^2)$ and
   $|\sigma_{\mathrm{FCN}} + \Omega(1 + (A/A_m) e_f)| \le K|\Omega|(e^2 + e_f^2)$; so in
   inertial space the FCN frequency $\sigma_{\mathrm{FCN}} + \Omega$ is
   $-(A/A_m) e_f \Omega$ within the same bound.
3. Love: let $0 < A < C$, $G, a > 0$, $\Omega \ne 0$, $e = (C - A)/A$, $\sigma_E = e\Omega$,
   $k_s = 3G(C - A)/(a^5\Omega^2)$ and $\kappa = k_2 a^5 \Omega^2/(3G)$, where the Love number
   satisfies $0 \le k_2 \le k_s$. The elastic wobble equation
   $(A + \kappa) m' + i\Omega(A - C + \kappa) m = 0$ of a planet of radius $a$ without fluid
   core has a solution $\alpha e^{i\lambda t}$ with $\alpha \ne 0$ for exactly one real
   $\lambda = \sigma_C$, and $|\sigma_C - \sigma_E(1 - k_2/k_s)| \le |\sigma_E| \, e \, k_2/k_s$.

Sources:
- S. S. Hough, The oscillations of a rotating ellipsoidal shell containing fluid, *Philosophical
  Transactions of the Royal Society of London, Series A* 186 (1895), pp. 469-506,
  [DOI:10.1098/rsta.1895.0012](https://doi.org/10.1098/rsta.1895.0012), credited through V.
  Dehant and P. M. Mathews, *Precession, Nutation and Wobble of the Earth*, Cambridge University
  Press, 2015, chapter "Nutations of a non-rigid Earth", pp. 257-329,
  [DOI:10.1017/cbo9781316136133.008](https://doi.org/10.1017/cbo9781316136133.008) (not read;
  unverified).
- H. Poincaré, Sur la précession des corps déformables, *Bulletin Astronomique* 27 (1910), pp.
  321-356, [DOI:10.3406/bastr.1910.12831](https://doi.org/10.3406/bastr.1910.12831), credited
  through V. Dehant and P. M. Mathews, *Precession, Nutation and Wobble of the Earth*, Cambridge
  University Press, 2015, chapter "Nutations of a non-rigid Earth", pp. 257-329,
  [DOI:10.1017/cbo9781316136133.008](https://doi.org/10.1017/cbo9781316136133.008) (not read;
  unverified).
- A. E. H. Love, The yielding of the earth to disturbing forces, *Proceedings of the Royal
  Society of London, Series A* 82 (1909), pp. 73-88,
  [DOI:10.1098/rspa.1909.0008](https://doi.org/10.1098/rspa.1909.0008), credited through A. E.
  H. Love, *Some Problems of Geodynamics*, Cambridge University Press, 1911, Ch. IV, §60, pp.
  54-55 (not read; unverified). -/
public theorem_wanted poincare_hough_love_core_precession_chandler :
    (∀ (A C Ω : ℝ) (ω : ℝ → Point3), 0 < A → A < C → IsEulerFreeRotation A C ω →
      ω 0 2 = Ω →
      let σE := (C - A) / A * Ω
      ∀ t : ℝ, ω t 2 = Ω ∧
        ω t 0 = ω 0 0 * Real.cos (σE * t) - ω 0 1 * Real.sin (σE * t) ∧
        ω t 1 = ω 0 0 * Real.sin (σE * t) + ω 0 1 * Real.cos (σE * t)) ∧
    (∀ (Am Af Ω : ℝ), 0 < Am → 0 < Af → Ω ≠ 0 →
      ∃ K δ : ℝ, 0 < δ ∧ ∀ C Cf : ℝ,
        let A := Am + Af
        let e := (C - A) / A
        let ef := (Cf - Af) / Af
        0 < e → e < δ → 0 < ef → ef < δ →
        ∃ l₁ l₂ : ℝ, l₁ ≠ l₂ ∧
          (∀ lam : ℝ, IsPoincareModeFreq A C Af Cf Ω lam ↔ lam = l₁ ∨ lam = l₂) ∧
          |l₁ - A / Am * e * Ω| ≤ K * |Ω| * (e ^ 2 + ef ^ 2) ∧
          |l₂ + Ω * (1 + A / Am * ef)| ≤ K * |Ω| * (e ^ 2 + ef ^ 2) ∧
          |(l₂ + Ω) + A / Am * ef * Ω| ≤ K * |Ω| * (e ^ 2 + ef ^ 2)) ∧
    ∀ (A C G k₂ a Ω : ℝ), 0 < A → A < C → 0 < G → 0 < a → Ω ≠ 0 →
      let σE := (C - A) / A * Ω
      let ks := 3 * G * (C - A) / (a ^ 5 * Ω ^ 2)
      let κ := k₂ * a ^ 5 * Ω ^ 2 / (3 * G)
      0 ≤ k₂ → k₂ ≤ ks →
      ∃ σC : ℝ,
        (∀ lam : ℝ, (∃ α : ℂ, α ≠ 0 ∧ IsElasticWobble A C κ Ω
            (fun t => α * Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ)))) ↔ lam = σC) ∧
        |σC - σE * (1 - k₂ / ks)| ≤ |σE| * ((C - A) / A) * (k₂ / ks)

end

end WantedExt.EarthScience.PlanetaryTidesNutationCorePrecessionWanted

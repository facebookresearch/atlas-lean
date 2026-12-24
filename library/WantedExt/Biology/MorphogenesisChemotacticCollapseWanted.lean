/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.TwoDimensionalPatlakKellerSegel
public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.Topology.Algebra.Support
public import WantedExt.Biology.CellECMViscoelasticWanted

/-!
# Morphogenesis and chemotactic collapse

Target statements for five results of biological pattern formation:

1. **Herrero–Velázquez chemotactic collapse.** The two-dimensional parabolic–elliptic
   Patlak–Keller–Segel system has radial solutions that blow up in finite time $T$,
   concentrating the quantized mass $8\pi$ at the origin on top of an integrable background, with
   core profile the stationary soliton $U(y) = 8/(1 + |y|^2)^2$ at the logarithmically corrected
   collapse scale $C\sqrt{T - t}\,\exp(-\sqrt{|\ln(T - t)|/2})$.
2. **Fibonacci phyllotaxis.** Along the Fibonacci branch of the van Iterson diagram, helical
   lattices are rhombic with opposed parastichy pair $(F_k, F_{k+1})$, are fixed points of
   Hofmeister's placement rule, switch to $(F_{k+1}, F_{k+2})$ at hexagonal lattices as the rise
   decreases, and have divergence converging to $\varphi^{-2}$ turns, the golden angle
   $2\pi/\varphi^2$.
3. **Morphoelastic surface instability.** For an incompressible neo-Hookean half-space growing
   laterally under lateral constraint, the decomposition $F = AG$ produces a compressive residual
   stress, and the incremental equilibrium problem has a nontrivial surface mode exactly at the
   critical growth factor $\gamma_c$, the positive root of $\gamma^6 - 3\gamma^4 - \gamma^2 - 1 = 0$
   (Biot's condition in growth form).
4. **Gierer–Meinhardt spikes.** The explicit homoclinic ground state
   $w(y) = \tfrac32\operatorname{sech}^2(y/2)$ of $w'' - w + w^2 = 0$, and Wei's nonlocal
   eigenvalue theorem, the spectral criterion behind the competition and Hopf thresholds of spike
   patterns.
5. **Oster–Murray–Harris mechanochemical morphogenesis.** The dispersion relation of the
   one-dimensional linearized mechanical model, and the critical traction $\tau_c$ above which a
   finite band of wavenumbers is unstable.

The time and space derivatives of the linearized Oster–Murray–Harris model are those of the
cell–ECM viscoelastic model. Every other function and matrix of the statements is written out
inside the statement that uses it.

## References

- M. A. Herrero and J. J. L. Velázquez, *Singularity patterns in a chemotaxis model*,
  Math. Ann. 306 (1996), 583–623 (not read; unverified).
- M. A. Herrero and J. J. L. Velázquez, *A blow-up mechanism for a chemotaxis model*,
  Ann. Sc. Norm. Super. Pisa Cl. Sci. (4) 24 (1997), 633–683.
- P. Raphaël and R. Schweyer, *On the stability of critical chemotactic aggregation*,
  Math. Ann. 359 (2014), 267–377.
- C. Collot, T. Ghoul, N. Masmoudi and V. T. Nguyen, *Refined description and stability for
  singular solutions of the 2D Keller–Segel system*, Comm. Pure Appl. Math. 75 (2022).
- S. Douady and Y. Couder, *Phyllotaxis as a dynamical self organizing process I–III*,
  J. Theor. Biol. 178 (1996), 255–312: Part II, 275–294, and Part III, 295–312; Part I,
  255–274 (not read; unverified).
- P. Atela, C. Golé and S. Hotton, *A dynamical system for plant pattern formation: a rigorous
  analysis*, J. Nonlinear Sci. 12 (2002), 641–676.
- M. A. Biot, *Surface instability of rubber in compression*, Appl. Sci. Res. A 12 (1963),
  168–182 (not read; unverified).
- M. Ben Amar and A. Goriely, *Growth and instability in elastic tissues*, J. Mech. Phys. Solids
  53 (2005), 2284–2319.
- M. Destrade, *Rayleigh waves and surface stability for Bell materials in compression;
  comparison with rubber*, Q. J. Mech. Appl. Math. 56 (2003), 593–604.
- A. Goriely, *The Mathematics and Mechanics of Biological Growth*, Springer, 2017
  (not read; unverified).
- J. Wei, *On single interior spike solutions of the Gierer–Meinhardt system: uniqueness and
  spectrum estimates*, European J. Appl. Math. 10 (1999), 353–378 (not read; unverified).
- J. Wei and M. Winter, *Spikes for the two-dimensional Gierer–Meinhardt system: the weak
  coupling case*, J. Nonlinear Sci. 11 (2001), 415–458.
- M. J. Ward and J. Wei, *Hopf bifurcations and oscillatory instabilities of spike solutions for
  the one-dimensional Gierer–Meinhardt model*, J. Nonlinear Sci. 13 (2003), 209–264.
- G. F. Oster, J. D. Murray and A. K. Harris, *Mechanical aspects of mesenchymal morphogenesis*,
  J. Embryol. Exp. Morphol. 78 (1983), 83–125 (not read; unverified).
- J. D. Murray, *Mathematical Biology II: Spatial Models and Biomedical Applications*, 3rd ed.,
  Springer, 2003, https://doi.org/10.1007/b98869, Chapter 6 (not read; unverified).
-/

@[expose] public section

open Filter Topology MeasureTheory
open scoped ContDiff Matrix

namespace WantedExt.Biology.MorphogenesisChemotacticCollapseWanted

open WantedExt.Biology.TwoDimensionalPatlakKellerSegelWanted (Plane mass IsPKSSolution)
open WantedExt.Biology.CellECMViscoelasticWanted (timeDeriv spaceDeriv)

/-! ## Herrero–Velázquez chemotactic collapse -/

/-- **Herrero–Velázquez chemotactic collapse with quantized $8\pi$ concentration, as a statement
to prove.** Write $|y|$ for the Euclidean norm on $\mathbb R^2$, let
$U(y) = 8/(1 + |y|^2)^2$ be the stationary Keller–Segel soliton, and for a prefactor $C$ and
times $t < T$ let
$R_C(t) = C\sqrt{T - t}\,\exp(-\sqrt{|\ln(T - t)|/2})$
be the logarithmically corrected collapse scale. Then $\int_{\mathbb R^2} U = 8\pi$, and there
are a time $T > 0$, initial data $u_0 : \mathbb R^2 \to \mathbb R$ and functions
$u, v : \mathbb R^2 \times \mathbb R \to \mathbb R$ such that:

1. $u_0$ is smooth ($C^\infty$), nonnegative, integrable and radial ($u_0(x) = u_0(y)$ whenever
   $|x| = |y|$), with supercritical mass $\int_{\mathbb R^2} u_0 > 8\pi$;
2. $(u, v)$ is a classical solution on $\mathbb R^2 \times (0, T)$ of the parabolic–elliptic
   Patlak–Keller–Segel system with chemotactic sensitivity $1$ and initial data $u_0$, in the
   following sense: $u(x, 0) = u_0(x)$ for every $x$, and
   $\int_{\mathbb R^2} |u(x, t) - u_0(x)|\,dx \to 0$ as $t \to 0^+$; and for every
   $x \in \mathbb R^2$ and every $t \in (0, T)$, $u(x, t) \ge 0$, the slice $u(\cdot, t)$ is
   integrable, $u(\cdot, t)$ and $v(\cdot, t)$ are $C^2$ on a neighborhood of $x$, $u(x, \cdot)$
   is differentiable at $t$, the function $y \mapsto \ln|x - y|\,u(y, t)$ is integrable, $v$ is
   the Newtonian potential
   $v(x, t) = -\frac{1}{2\pi}\int_{\mathbb R^2} \ln|x - y|\,u(y, t)\,dy$,
   and the Poisson equation $-\Delta v = u$ and the parabolic equation
   $\partial_t u = \Delta u - \nabla \cdot (u\nabla v)$ hold at $(x, t)$, where $\Delta$,
   $\nabla$ and $\nabla \cdot$ are the coordinate Laplacian, gradient and divergence in $x$;
3. every time slice $u(\cdot, t)$ with $0 < t < T$ is radial;
4. (quantized concentration) there is an integrable function $f \ge 0$ on $\mathbb R^2$ such that
   $u(\cdot, t) \to 8\pi\delta_0 + f$ as $t \to T^-$ against every continuous compactly supported
   test function $\varphi$, that is,
   $\int \varphi(x)\,u(x, t)\,dx \to 8\pi\varphi(0) + \int \varphi(x) f(x)\,dx$;
5. (collapse profile) there is a prefactor $C > 0$ such that
   $R_C(t)^2\,u(R_C(t)\,y, t) \to U(y)$ as $t \to T^-$, for every $y \in \mathbb R^2$.

Source: P. Raphaël and R. Schweyer, *On the stability of critical chemotactic aggregation*,
Math. Ann. 359 (2014), 267–377, Theorem 1.1, numbered as in the authors' 2012 submitted
manuscript (radial data of mass slightly above $8\pi$ that blow up in finite time with the
soliton profile, at a scale equal to $\sqrt{T - t}\,\exp(-\sqrt{|\ln(T - t)|/2})$ up to a
bounded factor); C. Collot, T. Ghoul, N. Masmoudi and V. T. Nguyen, *Refined description and
stability for singular solutions of the 2D Keller–Segel system*, Comm. Pure Appl. Math. 75
(2022), Theorem 1.1 and the scale law (12), numbered as in arXiv:1912.00721v3 (blow-up with the
soliton profile at a scale asymptotic to $R_C$ for an explicit constant $C$). The collapse of
radial solutions to a Dirac mass at the origin goes back to M. A. Herrero and
J. J. L. Velázquez, *A blow-up mechanism for a chemotaxis model*, Ann. Sc. Norm. Super. Pisa
Cl. Sci. (4) 24 (1997), 633–683, Theorem 1.1, in a disk with Neumann boundary conditions and a
parabolic equation for the chemical, and, as stated in the 1997 paper, Section 1, to their
earlier paper *Singularity patterns in a chemotaxis model*, Math. Ann. 306 (1996), 583–623,
Theorem 1 (not read; unverified), for the elliptic case in a disk. The precise
classical-solution conditions of item 2 are formulated here; the credits do not cover them in
this form. -/
theorem_wanted chemotactic_collapse_blowup_profile :
    let U : Plane → ℝ := fun y => 8 / (1 + ‖y‖ ^ 2) ^ 2
    let R : ℝ → ℝ → ℝ → ℝ := fun C T t =>
      C * Real.sqrt (T - t) * Real.exp (-Real.sqrt (|Real.log (T - t)| / 2))
    (∫ y, U y) = 8 * Real.pi ∧
    ∃ T : ℝ, 0 < T ∧ ∃ u₀ : Plane → ℝ, ∃ u v : Plane → ℝ → ℝ,
      ContDiff ℝ ∞ u₀ ∧ (∀ x, 0 ≤ u₀ x) ∧ Integrable u₀ ∧
      (∀ x y : Plane, ‖x‖ = ‖y‖ → u₀ x = u₀ y) ∧
      8 * Real.pi < mass u₀ ∧
      IsPKSSolution 1 u₀ T u v ∧
      (∀ t ∈ Set.Ioo 0 T, ∀ x y : Plane, ‖x‖ = ‖y‖ → u x t = u y t) ∧
      (∃ f : Plane → ℝ, Integrable f ∧ (∀ x, 0 ≤ f x) ∧
        ∀ φ : Plane → ℝ, Continuous φ → HasCompactSupport φ →
          Tendsto (fun t => ∫ x, φ x * u x t) (𝓝[<] T)
            (𝓝 (8 * Real.pi * φ 0 + ∫ x, φ x * f x))) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ y : Plane,
        Tendsto (fun t => R C T t ^ 2 * u (R C T t • y) t) (𝓝[<] T) (𝓝 (U y))

/-! ## Fibonacci phyllotaxis -/

/-- **Opposed rhombic helical lattice.** Measure angles in turns. For a real $\theta$ let
$\langle\theta\rangle = \theta - \lfloor\theta + 1/2\rfloor$, which lies in $[-1/2, 1/2)$, be
its signed offset from the nearest integer (halves round up), so that $|\langle\theta\rangle|$ is
the distance from $\theta$ to $0$ on a circle of circumference $1$. In the helical lattice with
divergence $d$ and rise $h$, the $j$-th previous primordium sits at angle $jd$ and height $jh$,
and its squared cylindrical distance from the rim point at angle $\theta$ is
$\delta_\theta(j) = \langle\theta - jd\rangle^2 + (jh)^2$.
For natural numbers $m$ and $n$, the lattice is rhombic with opposed parastichy pair $(m, n)$
when $1 \le m < n$, $\delta_0(m) = \delta_0(n)$, $\delta_0(m) \le \delta_0(j)$ for every
natural number $j \ge 1$, and $\langle md\rangle\,\langle nd\rangle < 0$: the primordia $m$ and
$n$ are equally far from the rim point $0$, no previous primordium is closer, and they lie on
opposite sides of $0$.

Source: P. Atela, C. Golé and S. Hotton, *A dynamical system for plant pattern formation: a
rigorous analysis*, J. Nonlinear Sci. 12 (2002), 641–676, Section 4.1 (canonical bases of a
helical lattice, opposed bases and rhombic canonical bases, with parastichy numbers $m$ and
$n$) and Section 5.3 (opposed rhombic lattices), numbered as in the authors' version dated
1 July 2002. Atela, Golé and Hotton also take the circumference to be $1$; the formulation by
squared distances from the rim point $0$ and the rounding convention at half-integers are
chosen here. -/
def IsOpposedRhombic (d h : ℝ) (m n : ℕ) : Prop :=
  let offset : ℝ → ℝ := fun θ => θ - round θ
  let sqDist : ℝ → ℕ → ℝ := fun θ j =>
    offset (θ - (j : ℝ) * d) ^ 2 + ((j : ℝ) * h) ^ 2
  1 ≤ m ∧ m < n ∧ sqDist 0 m = sqDist 0 n ∧
    (∀ j : ℕ, 1 ≤ j → sqDist 0 m ≤ sqDist 0 j) ∧
    offset ((m : ℝ) * d) * offset ((n : ℝ) * d) < 0

/-- **Fibonacci branch of phyllotactic fixed points, as a statement to prove.** Measure angles
in turns. Write $F_0 = 0$, $F_1 = 1$, $F_{k+2} = F_{k+1} + F_k$ for the Fibonacci numbers and
$\varphi = (1 + \sqrt 5)/2$ for the golden ratio. For a real $\theta$ let
$\langle\theta\rangle = \theta - \lfloor\theta + 1/2\rfloor$, which lies in $[-1/2, 1/2)$, be
its signed offset from the nearest integer. In the helical lattice with divergence $d$ and rise
$h$, the $j$-th previous primordium sits at angle $jd$ and height $jh$; let
$\delta^{d,h}_\theta(j) = \langle\theta - jd\rangle^2 + (jh)^2$
be its squared cylindrical distance from the rim point at angle $\theta$. There are transition
rises $h_k$, for natural numbers $k$, and a divergence function $D : \mathbb R \to \mathbb R$
such that:

1. $h_3 = \sqrt 3/14$ and $D(h_3) = 5/14$ (the hexagonal lattice with parastichies $1$, $2$,
   $3$);
2. $0 < h_{k+1} < h_k$ for every $k \ge 3$, and $h_k \to 0$ as $k \to \infty$;
3. $D$ is continuous on $(0, h_3]$;
4. for every $k \ge 3$ and every rise $\eta \in [h_{k+1}, h_k]$, writing $d = D(\eta)$ and
   $\delta = \delta^{d,\eta}$:
   - the lattice with divergence $d$ and rise $\eta$ is rhombic with opposed parastichy pair
     $(F_k, F_{k+1})$, that is, $1 \le F_k < F_{k+1}$, $\delta_0(F_k) = \delta_0(F_{k+1})$,
     $\delta_0(F_k) \le \delta_0(j)$ for every natural number $j \ge 1$, and
     $\langle F_k d\rangle\,\langle F_{k+1} d\rangle < 0$ (the two primordia lie on opposite
     sides of the rim point $0$);
   - it is a fixed point of Hofmeister's rule with a unique new site: every rim angle $\theta$
     with $\langle\theta\rangle \ne 0$ has a previous primordium $j \ge 1$ with
     $\delta_\theta(j) < \delta_0(F_k)$, the nearest squared distance from the lattice site $0$;
5. $D(\eta) \to \varphi^{-2}$ as $\eta \to 0^+$, a divergence of $\varphi^{-2}$ turns (the
   golden angle $2\pi/\varphi^2$).

Consecutive intervals share the endpoint $h_{k+1}$, where the lattice is rhombic for both
$(F_k, F_{k+1})$ and $(F_{k+1}, F_{k+2})$: this is the hexagonal transition
$(F_k, F_{k+1}) \mapsto (F_{k+1}, F_{k+2})$. Only the fixed points of Hofmeister's rule are
asserted, not their stability under the placement dynamics.

Source: P. Atela, C. Golé and S. Hotton, *A dynamical system for plant pattern formation: a
rigorous analysis*, J. Nonlinear Sci. 12 (2002), 641–676, Theorem 3 in Section 5 with the
conditions (p1)–(p3) stated after it (the fixed points form branches of rhombic lattices with
opposed parastichy bases, and the two Fibonacci branches converge to the divergences $\tau$ and
$1 - \tau = \varphi^{-2}$, where $\tau = (\sqrt5 - 1)/2$), and Proposition 5.4 (the Fibonacci
rule: as the rise decreases, a parastichy pair $(m, n)$ with $m > n$ passes to $(m, m + n)$),
all numbered as in the authors' version dated 1 July 2002; S. Douady and Y. Couder,
*Phyllotaxis as a dynamical self organizing process I–III*, J. Theor. Biol. 178 (1996),
255–312, Part I, Fig. 4 (not read; unverified), as cited in Part II, Section 3, which refers to
that figure for the main branch of the divergence diagram. The credits do not cover the
explicit values $h_3 = \sqrt{3}/14$ and $D(h_3) = 5/14$, and the measurement of distances from
the rim point $0$ is chosen here. -/
theorem_wanted fibonacci_phyllotaxis_branch :
    let offset : ℝ → ℝ := fun θ => θ - round θ
    let sqDist : ℝ → ℝ → ℝ → ℕ → ℝ := fun d h θ j =>
      offset (θ - (j : ℝ) * d) ^ 2 + ((j : ℝ) * h) ^ 2
    ∃ hk : ℕ → ℝ, ∃ D : ℝ → ℝ,
      hk 3 = Real.sqrt 3 / 14 ∧ D (hk 3) = 5 / 14 ∧
      (∀ k : ℕ, 3 ≤ k → 0 < hk (k + 1) ∧ hk (k + 1) < hk k) ∧
      Tendsto hk atTop (𝓝 0) ∧
      ContinuousOn D (Set.Ioc 0 (hk 3)) ∧
      (∀ k : ℕ, 3 ≤ k → ∀ η ∈ Set.Icc (hk (k + 1)) (hk k),
        IsOpposedRhombic (D η) η (Nat.fib k) (Nat.fib (k + 1)) ∧
        ∀ θ : ℝ, offset θ ≠ 0 → ∃ j : ℕ, 1 ≤ j ∧
          sqDist (D η) η θ j < sqDist (D η) η 0 (Nat.fib k)) ∧
      Tendsto D (𝓝[>] 0) (𝓝 (Real.goldenRatio⁻¹ ^ 2))

/-! ## Morphoelastic surface instability -/

/-- **Incremental surface mode of a prestretched neo-Hookean half-space.** Let $\mu$ be a shear
modulus, $k$ a wavenumber, and $\ell_1, \ell_2$ the stretches of a plane-strain prestretch
$\operatorname{diag}(\ell_1, \ell_2)$ of an incompressible neo-Hookean half-space $x_2 < 0$,
held traction-free on $x_2 = 0$ by the base pressure $\mu\ell_2^2$. Real functions
$U_1, U_2, P$ on $\mathbb R$ form an incremental surface mode, with incremental displacement
$(U_1(x_2)\sin(kx_1), U_2(x_2)\cos(kx_1))$ and incremental pressure $P(x_2)\cos(kx_1)$, when:

- $U_1$ and $U_2$ are of class $C^2$ and $P$ is of class $C^1$ on $\mathbb R$;
- for every $y < 0$, the incremental equilibrium equations
  $\mu(\ell_2^2 U_1''(y) - \ell_1^2 k^2 U_1(y)) = -kP(y)$ and
  $\mu(\ell_2^2 U_2''(y) - \ell_1^2 k^2 U_2(y)) = P'(y)$
  and the incompressibility condition $kU_1(y) + U_2'(y) = 0$ hold;
- at the surface, the incremental traction-free conditions $U_1'(0) - kU_2(0) = 0$ (shear) and
  $2\mu\ell_2^2 U_2'(0) - P(0) = 0$ (normal) hold;
- $U_1(y)$, $U_2(y)$ and $P(y)$ tend to $0$ as $y \to -\infty$.

Source: A. Goriely, *The Mathematics and Mechanics of Biological Growth*, Springer, 2017,
Section 11.8.2 (the half-plane in compression) and Section 11.10.1 (bifurcation of the
half-plane) (not read; unverified). The incremental formalism is that of M. Ben Amar and
A. Goriely, *Growth and instability in elastic tissues*, J. Mech. Phys. Solids 53 (2005),
2284–2319, Section 3. The coordinates and the form of the modes are chosen here. -/
def IsIncrementalSurfaceMode (μ l₁ l₂ k : ℝ) (U₁ U₂ P : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 U₁ ∧ ContDiff ℝ 2 U₂ ∧ ContDiff ℝ 1 P ∧
    (∀ y : ℝ, y < 0 →
      μ * (l₂ ^ 2 * deriv (deriv U₁) y - l₁ ^ 2 * k ^ 2 * U₁ y) = -(k * P y) ∧
      μ * (l₂ ^ 2 * deriv (deriv U₂) y - l₁ ^ 2 * k ^ 2 * U₂ y) = deriv P y ∧
      k * U₁ y + deriv U₂ y = 0) ∧
    deriv U₁ 0 - k * U₂ 0 = 0 ∧
    2 * μ * l₂ ^ 2 * deriv U₂ 0 - P 0 = 0 ∧
    Tendsto U₁ atBot (𝓝 0) ∧ Tendsto U₂ atBot (𝓝 0) ∧ Tendsto P atBot (𝓝 0)

/-- **Growth-induced surface instability of a laterally constrained growing half-space, as a
statement to prove.** Let $\mu > 0$ be a shear modulus. For a growth factor $\gamma$, in plane
strain with indices $1, 2$, let $G = \operatorname{diag}(\gamma, 1)$ be the lateral growth
tensor, $F = \operatorname{diag}(1, \gamma)$ the total deformation gradient of the laterally
constrained grown half-space (no lateral displacement, thickening by $\gamma$ normal to the
surface), $A = \operatorname{diag}(\gamma^{-1}, \gamma)$ the elastic tensor, and
$\sigma = \mu AA^{\mathsf T} - \mu\gamma^2 I$
the Cauchy stress of an incompressible neo-Hookean material with elastic deformation $A$ and
base pressure $\mu\gamma^2$. Then:

1. for every $\gamma > 0$:
   - (multiplicative decomposition) $AG = F$ and $\det A = 1$;
   - (residually stressed base state) $\sigma_{22} = 0$ and $\sigma_{12} = 0$ (traction-free
     surface), and the lateral stress is $\sigma_{11} = \mu(\gamma^{-2} - \gamma^2)$;
   - (bifurcation condition) for every wavenumber $k > 0$, the incremental problem below has a
     solution $(U_1, U_2, P)$ with $U_1(y) \ne 0$ or $U_2(y) \ne 0$ at some $y \le 0$ if and
     only if $\gamma^6 - 3\gamma^4 - \gamma^2 - 1 = 0$;
2. this polynomial has exactly one positive root $\gamma_c$;
3. every positive root $\gamma_c$ satisfies Biot's condition $\xi^3 + \xi^2 + 3\xi - 1 = 0$ for
   the stretch ratio $\xi = \gamma_c^{-2}$, and $1.839 < \gamma_c < 1.8393$.

The incremental problem is the plane-strain incremental surface mode with wavenumber $k$ of the
incompressible neo-Hookean half-space $x_2 < 0$ with shear modulus $\mu$, prestretched by
$\operatorname{diag}(\gamma^{-1}, \gamma)$ and held traction-free on $x_2 = 0$ by the base
pressure $\mu\gamma^2$, with incremental displacement $(U_1(x_2)\sin(kx_1), U_2(x_2)\cos(kx_1))$
and incremental pressure $P(x_2)\cos(kx_1)$. Its solutions are the real functions
$U_1, U_2, P$ on $\mathbb R$, with $U_1$ and $U_2$ of class $C^2$ and $P$ of class $C^1$, such
that for every $y < 0$
$\mu(\gamma^2 U_1''(y) - \gamma^{-2} k^2 U_1(y)) = -kP(y)$,
$\mu(\gamma^2 U_2''(y) - \gamma^{-2} k^2 U_2(y)) = P'(y)$ and
$kU_1(y) + U_2'(y) = 0$; at the surface $U_1'(0) - kU_2(0) = 0$ and
$2\mu\gamma^2 U_2'(0) - P(0) = 0$; and $U_1(y)$, $U_2(y)$ and $P(y)$ tend to $0$ as
$y \to -\infty$. Thresholds for growing spherical or cylindrical shells are not asserted.

Source: M. Ben Amar and A. Goriely, *Growth and instability in elastic tissues*, J. Mech. Phys.
Solids 53 (2005), 2284–2319, Section 2, equation (1) (the decomposition $F = AG$), and
Section 3 (incremental deformations of a grown body); M. Destrade, *Rayleigh waves and surface
stability for Bell materials in compression; comparison with rubber*, Q. J. Mech. Appl. Math.
56 (2003), 593–604, Section 3.3, equation (3.8) (Biot's bifurcation criterion
$\lambda_1^3 + \lambda_1^2\lambda_2 + 3\lambda_1\lambda_2^2 - \lambda_2^3 = 0$ for an
incompressible neo-Hookean half-space with stretch $\lambda_1$ along the surface and
$\lambda_2$ normal to it, which is the condition of item 3 for $\xi = \lambda_1/\lambda_2$);
A. Goriely, *The Mathematics and Mechanics of Biological Growth*, Springer, 2017,
Sections 11.8.2 and 11.10.1 (not read; unverified). Ben Amar and Goriely apply the formalism to
growing spherical shells, not to the half-space, and the credits do not cover the growth form
of the bifurcation condition or the explicit bracket $1.839 < \gamma_c < 1.8393$. -/
theorem_wanted growing_half_space_surface_instability (μ : ℝ) (hμ : 0 < μ) :
    let G : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun γ => !![γ, 0; 0, 1]
    let F : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun γ => !![1, 0; 0, γ]
    let A : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun γ => !![γ⁻¹, 0; 0, γ]
    let stress : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun γ =>
      μ • (A γ * (A γ)ᵀ) - (μ * γ ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    (∀ γ : ℝ, 0 < γ →
      A γ * G γ = F γ ∧ (A γ).det = 1 ∧
      stress γ 1 1 = 0 ∧ stress γ 0 1 = 0 ∧ stress γ 0 0 = μ * (γ⁻¹ ^ 2 - γ ^ 2) ∧
      ∀ k : ℝ, 0 < k →
        ((∃ U₁ U₂ P : ℝ → ℝ, IsIncrementalSurfaceMode μ γ⁻¹ γ k U₁ U₂ P ∧
            ∃ y : ℝ, y ≤ 0 ∧ (U₁ y ≠ 0 ∨ U₂ y ≠ 0)) ↔
          γ ^ 6 - 3 * γ ^ 4 - γ ^ 2 - 1 = 0)) ∧
    (∃! γc : ℝ, 0 < γc ∧ γc ^ 6 - 3 * γc ^ 4 - γc ^ 2 - 1 = 0) ∧
    ∀ γc : ℝ, 0 < γc → γc ^ 6 - 3 * γc ^ 4 - γc ^ 2 - 1 = 0 →
      (γc⁻¹ ^ 2) ^ 3 + (γc⁻¹ ^ 2) ^ 2 + 3 * γc⁻¹ ^ 2 - 1 = 0 ∧
      1.839 < γc ∧ γc < 1.8393

/-! ## Gierer–Meinhardt spikes -/

/-- **Homoclinic ground state of the Gierer–Meinhardt spike, as a statement to prove.** Let
$w(y) = \tfrac32\operatorname{sech}^2(y/2)$ and
$w'(y) = -\tfrac32\tanh(y/2)\operatorname{sech}^2(y/2)$ for real $y$, the activator ground
state for the exponent $p = 2$ and its claimed derivative. Then:

1. for every $y$, $w$ has derivative $w'(y)$ at $y$, and $w'$ has derivative $w(y) - w(y)^2$
   at $y$, so that $w'' - w + w^2 = 0$;
2. $w$ is positive and even, and $w(y) \to 0$ as $y \to \pm\infty$;
3. $\int_{\mathbb R} w = 6$ and $\int_{\mathbb R} w^2 = 6$;
4. (uniqueness) every function $v : \mathbb R \to \mathbb R$ of class $C^2$ with
   $v'' = v - v^2$ on $\mathbb R$, $v > 0$, and $v(y) \to 0$ as $y \to \pm\infty$ is a
   translate of $w$: there is a real $c$ with $v(y) = w(y - c)$ for every $y$.

Source: M. J. Ward and J. Wei, *Hopf bifurcations and oscillatory instabilities of spike
solutions for the one-dimensional Gierer–Meinhardt model*, J. Nonlinear Sci. 13 (2003),
209–264, Section 2, equation (2.2) (the unique positive solution on the line of
$w'' - w + w^p = 0$ that tends to $0$ at infinity), and Appendix B (its explicit form for
$p = 2$), numbered as in the authors' preprint. The credits do not cover the integral
normalization $\int w = \int w^2 = 6$. -/
theorem_wanted gierer_meinhardt_ground_state :
    let w : ℝ → ℝ := fun y => 3 / 2 * (Real.cosh (y / 2))⁻¹ ^ 2
    let w' : ℝ → ℝ := fun y => -(3 / 2) * Real.tanh (y / 2) * (Real.cosh (y / 2))⁻¹ ^ 2
    (∀ y : ℝ, HasDerivAt w (w' y) y ∧ HasDerivAt w' (w y - w y ^ 2) y) ∧
    (∀ y : ℝ, 0 < w y) ∧ (∀ y : ℝ, w (-y) = w y) ∧
    Tendsto w atTop (𝓝 0) ∧ Tendsto w atBot (𝓝 0) ∧
    (∫ y, w y) = 6 ∧ (∫ y, w y ^ 2) = 6 ∧
    ∀ v : ℝ → ℝ, ContDiff ℝ 2 v → (∀ y, deriv (deriv v) y = v y - v y ^ 2) →
      (∀ y, 0 < v y) → Tendsto v atTop (𝓝 0) → Tendsto v atBot (𝓝 0) →
      ∃ c : ℝ, ∀ y, v y = w (y - c)

/-- **Wei's nonlocal eigenvalue theorem for Gierer–Meinhardt spikes, as a statement to prove.**
Let $w(y) = \tfrac32\operatorname{sech}^2(y/2)$ be the activator ground state, with derivative
$w'(y) = -\tfrac32\tanh(y/2)\operatorname{sech}^2(y/2)$. For a real coupling $\gamma$, the
nonlocal eigenvalue operator for the exponents $p = r = 2$ sends a function
$\phi : \mathbb R \to \mathbb C$ to
$L\phi = \phi'' - \phi + 2w\phi - \gamma\,(\int_{\mathbb R} w\phi / \int_{\mathbb R} w^2)\,w^2$.
Consider eigenpairs $L\phi = \nu\phi$, holding at every point of $\mathbb R$, with
$\nu \in \mathbb C$ and $\phi$ not identically zero, of class $C^2$, with $\phi$, $\phi'$ and
$\phi''$ square-integrable.

1. (stability) If $\gamma > 1$, every such eigenvalue has $\operatorname{Re}\nu < 0$, or
   $\nu = 0$ and $\phi = cw'$ for a complex constant $c$.
2. (instability) If $\gamma < 1$, there is such an eigenpair with a real eigenvalue $\nu > 0$.

Multi-spike steady states, explicit competition and Hopf thresholds, and Gray–Scott
pulse-splitting thresholds are not asserted.

Source: M. J. Ward and J. Wei, *Hopf bifurcations and oscillatory instabilities of spike
solutions for the one-dimensional Gierer–Meinhardt model*, J. Nonlinear Sci. 13 (2003),
209–264, Section 2, Theorem 2.4, numbered as in the authors' preprint, with the exponents
$p = m = 2$ and $\alpha_0 = \gamma$ (for $\gamma > 0$, an eigenvalue $\nu \ne 0$ of largest
real part has $\operatorname{Re}\nu > 0$ if $\gamma < 1$ and $\operatorname{Re}\nu < 0$ if
$\gamma > 1$); J. Wei, *On single interior spike solutions of the Gierer–Meinhardt system:
uniqueness and spectrum estimates*, European J. Appl. Math. 10 (1999), 353–378, Theorem 1.4
and Lemma A (not read; unverified), as cited in Ward and Wei, proof of Theorem 2.4, for the
case $\gamma > 1$. The credits do not cover item 2 for $\gamma \le 0$, the reality of its
eigenvalue, or the description of the eigenvalue $0$ in item 1, and the regularity and
square-integrability conditions on the eigenfunctions are formulated here. -/
theorem_wanted gierer_meinhardt_nonlocal_eigenvalue (γ : ℝ) :
    let w : ℝ → ℝ := fun y => 3 / 2 * (Real.cosh (y / 2))⁻¹ ^ 2
    let w' : ℝ → ℝ := fun y => -(3 / 2) * Real.tanh (y / 2) * (Real.cosh (y / 2))⁻¹ ^ 2
    let L : (ℝ → ℂ) → ℝ → ℂ := fun φ y =>
      deriv (deriv φ) y - φ y + 2 * (w y : ℂ) * φ y -
        (γ : ℂ) * ((∫ z, (w z : ℂ) * φ z) / ((∫ z, w z ^ 2 : ℝ) : ℂ)) * ((w y ^ 2 : ℝ) : ℂ)
    (1 < γ → ∀ (ν : ℂ) (φ : ℝ → ℂ), ContDiff ℝ 2 φ → MemLp φ 2 → MemLp (deriv φ) 2 →
      MemLp (deriv (deriv φ)) 2 → (∃ y, φ y ≠ 0) →
      (∀ y, L φ y = ν * φ y) →
      ν.re < 0 ∨ (ν = 0 ∧ ∃ c : ℂ, ∀ y, φ y = c * (w' y : ℂ))) ∧
    (γ < 1 → ∃ ν : ℝ, 0 < ν ∧ ∃ φ : ℝ → ℂ, ContDiff ℝ 2 φ ∧ MemLp φ 2 ∧
      MemLp (deriv φ) 2 ∧ MemLp (deriv (deriv φ)) 2 ∧ (∃ y, φ y ≠ 0) ∧
      ∀ y, L φ y = (ν : ℂ) * φ y)

/-! ## Oster–Murray–Harris mechanochemical morphogenesis -/

/-- **Linearized Oster–Murray–Harris model.** The one-dimensional Oster–Murray–Harris
mechanochemical model linearized at the uniform state $(n_0, \rho_0, 0)$, with cell
diffusivity $D$, haptotactic coefficient $\alpha$, viscosity $\mu$, elastic modulus $E$,
long-range elasticity $\beta$, tethering coefficient $s$, and traction derivatives $T_n$ and
$T_\rho$ at the uniform state. Real functions $n(t, x)$, $\rho(t, x)$ and $u(t, x)$, the
perturbations of cell density, matrix density and matrix displacement, solve it when for all
real $t$ and $x$:

- $\partial_t n = D\partial_x^2 n - \alpha n_0\partial_x^2\rho - n_0\partial_x\partial_t u$
  (diffusion, haptotaxis, and advection by the matrix);
- $\partial_t\rho + \rho_0\partial_x\partial_t u = 0$ (matrix conservation);
- $\partial_x S = s\rho_0 u$ with
  $S = \mu\partial_x\partial_t u + E\partial_x u - E\beta\partial_x^3 u + T_n n + T_\rho\rho$
  (Kelvin–Voigt force balance with cell traction and tethering).

Each $\partial_t$ is the derivative in $t$ with $x$ fixed and each $\partial_x$ the derivative
in $x$ with $t$ fixed, applied in the order written ($\partial_x\partial_t u$ differentiates
$\partial_t u$ in $x$). No smoothness is assumed: a derivative that does not exist is taken as
$0$.

Source: J. D. Murray, *Mathematical Biology II: Spatial Models and Biomedical Applications*,
3rd ed., Springer, 2003, https://doi.org/10.1007/b98869, Chapter 6, Sections 6.2–6.3
(not read; unverified), for the Oster–Murray–Harris model and its linearization. The
convention that a derivative that does not exist is taken as $0$ is chosen here. -/
def IsLinearizedOMHSolution (D α μ E β s n₀ ρ₀ Tn Tρ : ℝ) (n ρ u : ℝ → ℝ → ℝ) : Prop :=
  ∀ t x : ℝ,
    timeDeriv n t x =
      D * spaceDeriv (spaceDeriv n) t x - α * n₀ * spaceDeriv (spaceDeriv ρ) t x -
        n₀ * spaceDeriv (timeDeriv u) t x ∧
    timeDeriv ρ t x + ρ₀ * spaceDeriv (timeDeriv u) t x = 0 ∧
    spaceDeriv (fun t' x' => μ * spaceDeriv (timeDeriv u) t' x' + E * spaceDeriv u t' x' -
        E * β * spaceDeriv (spaceDeriv (spaceDeriv u)) t' x' + Tn * n t' x' + Tρ * ρ t' x') t x =
      s * ρ₀ * u t x

/-- **Oster–Murray–Harris dispersion relation, as a statement to prove.** Let
$D, \alpha, \mu, E, \beta, s, n_0, \rho_0, T_n, T_\rho$ be real parameters, $k > 0$ a wavenumber
and $\sigma$ a growth rate with $\sigma \ne 0$ and $\sigma + Dk^2 \ne 0$. Consider the
one-dimensional Oster–Murray–Harris model linearized at the uniform state $(n_0, \rho_0, 0)$,
for perturbations $n, \rho, u$ of cell density, matrix density and displacement: for all real
$t$ and $x$,

- $\partial_t n = D\partial_x^2 n - \alpha n_0\partial_x^2\rho - n_0\partial_x\partial_t u$,
- $\partial_t\rho + \rho_0\partial_x\partial_t u = 0$, and
- $\partial_x S = s\rho_0 u$ with
  $S = \mu\partial_x\partial_t u + E\partial_x u - E\beta\partial_x^3 u + T_n n + T_\rho\rho$,

where each $\partial_t$ is the derivative in $t$ with $x$ fixed, each $\partial_x$ the
derivative in $x$ with $t$ fixed, and a derivative that does not exist is taken as $0$. Murray
(*Mathematical Biology II*, Chapter 6, Section 6.3; not read; unverified) gives the following
dispersion relation for this model: it has a normal-mode solution $n = Ne^{\sigma t}\cos(kx)$,
$\rho = Re^{\sigma t}\cos(kx)$, $u = Ue^{\sigma t}\sin(kx)$ with real amplitudes
$(N, R, U) \ne (0, 0, 0)$ if and only if
$A(\sigma + Dk^2) - n_0T_nk^2(\sigma + \alpha\rho_0k^2) = 0$, where
$A = \mu k^2\sigma + Ek^2 + E\beta k^4 + s\rho_0 - \rho_0T_\rho k^2$.

Source: J. D. Murray, *Mathematical Biology II: Spatial Models and Biomedical Applications*,
3rd ed., Springer, 2003, https://doi.org/10.1007/b98869, Chapter 6, Section 6.3
(not read; unverified). The nondegeneracy hypotheses $\sigma \ne 0$ and $\sigma + Dk^2 \ne 0$
are added here; the credit does not cover them in this form. -/
theorem_wanted omh_dispersion_relation (D α μ E β s n₀ ρ₀ Tn Tρ k σ : ℝ) (hk : 0 < k)
    (hσ : σ ≠ 0) (hσD : σ + D * k ^ 2 ≠ 0) :
    (∃ N R U : ℝ, (N ≠ 0 ∨ R ≠ 0 ∨ U ≠ 0) ∧
      IsLinearizedOMHSolution D α μ E β s n₀ ρ₀ Tn Tρ
        (fun t x => N * Real.exp (σ * t) * Real.cos (k * x))
        (fun t x => R * Real.exp (σ * t) * Real.cos (k * x))
        (fun t x => U * Real.exp (σ * t) * Real.sin (k * x))) ↔
      (μ * k ^ 2 * σ + E * k ^ 2 + E * β * k ^ 4 + s * ρ₀ - ρ₀ * Tρ * k ^ 2) *
          (σ + D * k ^ 2) -
        n₀ * Tn * k ^ 2 * (σ + α * ρ₀ * k ^ 2) = 0

/-- **Oster–Murray–Harris mechanical aggregation threshold, as a statement to prove.** Let
$\mu, E, \beta, s, n_0, \rho_0 > 0$, $\lambda \ge 0$, and let $\tau$ be a real traction
strength. Let $T(n, \rho) = \tau n\rho/(1 + \lambda n^2)$ be the cell traction stress exerted by
cells of density $n$ on extracellular matrix of density $\rho$, and set
$T_n = \tau\rho_0(1 - \lambda n_0^2)/(1 + \lambda n_0^2)^2$ and
$T_\rho = \tau n_0/(1 + \lambda n_0^2)$,
the critical traction
$\tau_c = (1 + \lambda n_0^2)^2(E + 2\sqrt{E\beta s\rho_0})/(2n_0\rho_0)$,
and the Oster–Murray–Harris dispersion function without cell motility and haptotaxis
$P(k, \sigma) = A(k, \sigma)\,\sigma - n_0T_nk^2\sigma$, where
$A(k, \sigma) = \mu k^2\sigma + Ek^2 + E\beta k^4 + s\rho_0 - \rho_0T_\rho k^2$. Then:

1. $T_n$ is the derivative of $n \mapsto T(n, \rho_0)$ at $n_0$, $T_\rho$ is the derivative of
   $\rho \mapsto T(n_0, \rho)$ at $\rho_0$, and
   $n_0T_n + \rho_0T_\rho = 2\tau n_0\rho_0/(1 + \lambda n_0^2)^2$;
2. some wavenumber $k > 0$ has a growth rate $\sigma > 0$ with $P(k, \sigma) = 0$ if and only
   if $\tau > \tau_c$;
3. if $\tau > \tau_c$, then with $\tau' = n_0T_n + \rho_0T_\rho$,
   $\Delta = (\tau' - E)^2 - 4E\beta s\rho_0$ and
   $k_\pm = \sqrt{((\tau' - E) \pm \sqrt{\Delta})/(2E\beta)}$,
   we have $\Delta > 0$ and $0 < k_- < k_+$, and the wavenumbers $k > 0$ having a growth rate
   $\sigma > 0$ with $P(k, \sigma) = 0$ are exactly those with $k_- < k < k_+$.

Murray (*Mathematical Biology II*, Chapter 6, Sections 6.3–6.4; not read; unverified) derives
the threshold and the band in items 2 and 3 for this model, and those two items are stated here
as Murray's claim.

Source: J. D. Murray, *Mathematical Biology II: Spatial Models and Biomedical Applications*,
3rd ed., Springer, 2003, https://doi.org/10.1007/b98869, Chapter 6, Sections 6.3–6.4
(not read; unverified). The derivative identities of item 1 and the closed form of the band
edges $k_\pm$ are computed here; the credit does not cover them in this form. -/
theorem_wanted omh_mechanical_traction_threshold (μ E β s n₀ ρ₀ lam τ : ℝ) (hμ : 0 < μ)
    (hE : 0 < E) (hβ : 0 < β) (hs : 0 < s) (hn₀ : 0 < n₀) (hρ₀ : 0 < ρ₀) (hlam : 0 ≤ lam) :
    let traction : ℝ → ℝ → ℝ := fun n ρ => τ * n * ρ / (1 + lam * n ^ 2)
    let Tn := τ * ρ₀ * (1 - lam * n₀ ^ 2) / (1 + lam * n₀ ^ 2) ^ 2
    let Tρ := τ * n₀ / (1 + lam * n₀ ^ 2)
    let τc := (1 + lam * n₀ ^ 2) ^ 2 * (E + 2 * Real.sqrt (E * β * s * ρ₀)) / (2 * n₀ * ρ₀)
    let P : ℝ → ℝ → ℝ := fun k σ =>
      (μ * k ^ 2 * σ + E * k ^ 2 + E * β * k ^ 4 + s * ρ₀ - ρ₀ * Tρ * k ^ 2) * σ -
        n₀ * Tn * k ^ 2 * σ
    HasDerivAt (fun n => traction n ρ₀) Tn n₀ ∧
    HasDerivAt (fun ρ => traction n₀ ρ) Tρ ρ₀ ∧
    n₀ * Tn + ρ₀ * Tρ = 2 * τ * n₀ * ρ₀ / (1 + lam * n₀ ^ 2) ^ 2 ∧
    ((∃ k : ℝ, 0 < k ∧ ∃ σ : ℝ, 0 < σ ∧ P k σ = 0) ↔ τc < τ) ∧
    (τc < τ →
      let τ' := n₀ * Tn + ρ₀ * Tρ
      let Δ := (τ' - E) ^ 2 - 4 * E * β * s * ρ₀
      let kMinus := Real.sqrt (((τ' - E) - Real.sqrt Δ) / (2 * E * β))
      let kPlus := Real.sqrt (((τ' - E) + Real.sqrt Δ) / (2 * E * β))
      0 < Δ ∧ 0 < kMinus ∧ kMinus < kPlus ∧
      ∀ k : ℝ, 0 < k →
        ((∃ σ : ℝ, 0 < σ ∧ P k σ = 0) ↔ kMinus < k ∧ k < kPlus))

end WantedExt.Biology.MorphogenesisChemotacticCollapseWanted

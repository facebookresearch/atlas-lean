/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Low-Reynolds-number biological locomotion

Three statements to prove, covering two classical results on swimming at zero Reynolds number.

1. **Purcell's scallop theorem and the geometry of self-propulsion after Shapere and Wilczek.**
   A deforming swimmer is described by a curve $s(t)$ in a real normed shape space $E$, by its
   position $X(t) \in \mathbb{R}^3$ and by its orientation $R(t)$, a linear operator on
   $\mathbb{R}^3$. A connection $A$ assigns to each shape $\sigma$ a linear map $A_\sigma$ from
   shape velocities to pairs $(U, W)$ of a velocity $U \in \mathbb{R}^3$ and a linear operator $W$
   on $\mathbb{R}^3$, and the motion solves $\dot X = R U$ and $\dot R = R \circ W$ with
   $(U, W) = A_{s(t)} \dot s(t)$. The first statement says that, for a continuous connection,
   the solution along a time-changed stroke is the time-changed solution, and that the net motion
   vanishes along every stroke $\sigma \circ \theta$ with $\theta(T) = \theta(0)$. The second
   says that, for a twice continuously differentiable connection, the net motion around every
   closed stroke vanishes when the curvature of $A$ vanishes, and that the small closed stroke
   $s_0 + \varepsilon \gamma$ moves the swimmer by $\varepsilon^2$ times one half of the loop
   integral of the curvature at $s_0$, up to $O(\varepsilon^3)$.
2. **G. I. Taylor's swimming sheet.** For a sheet $y = b \sin(kx - \omega t)$, Taylor's
   first-order stream function, up to a constant factor, is biharmonic above the sheet, satisfies
   the first-order boundary conditions on $y = 0$, and has horizontal velocity tending to $0$ far
   from the sheet; an explicit second-order stream function, given in the statement, satisfies
   the second-order conditions; and every second-order stream function satisfying those
   conditions has horizontal velocity tending to $\omega k / 2$ far from the sheet. Taylor (1951,
   Eq. (34), p. 454, and p. 455) and Lauga and Powers (2009, Section 5.1, Eq. (23), p. 9) give,
   at leading order in $b$, the swimming speed $\omega k b^2 / 2$, against the direction in which
   the waves travel. The statement is meant to express that result, for a sheet whose points move
   only vertically and for $\omega > 0$.

## References

- E. M. Purcell, *Life at low Reynolds number*, Amer. J. Phys. 45 (1977), 3–11.
- A. Shapere and F. Wilczek, *Geometry of self-propulsion at low Reynolds number*, J. Fluid Mech.
  198 (1989), 557–585 (not read; unverified).
- J. E. Avron and O. Raz, *A geometric theory of swimming: Purcell's swimmer and its symmetrized
  cousin*, preprint arXiv:0712.2047v1 (2007), published in New J. Phys. 10 (2008), 063016; the
  preprint was read, and its numbering is the one cited.
- E. Lauga and T. R. Powers, *The hydrodynamics of swimming microorganisms*, Rep. Prog. Phys. 72
  (2009), 096601.
- G. I. Taylor, *Analysis of the swimming of microscopic organisms*, Proc. R. Soc. Lond. A 209
  (1951), 447–461.
- E. Lauga, *Propulsion in a viscoelastic fluid*, Phys. Fluids 19 (2007), 083104.
-/

@[expose] public section

open Asymptotics Filter Topology

namespace WantedExt.Biology.LowReynoldsBiologicalLocomotionWanted

/-! ## The scallop theorem and the swimming connection -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Swimming kinematics along a shape stroke.**

Let $E$ be a real normed vector space, the shape space. Write $\mathbb{R}^3$ for
three-dimensional Euclidean space and $L(\mathbb{R}^3)$ for the space of linear operators on
$\mathbb{R}^3$. Let $A$ assign to every shape $\sigma \in E$ a continuous linear map
$A_\sigma \colon E \to \mathbb{R}^3 \times L(\mathbb{R}^3)$, and write
$A_\sigma v = (U_\sigma v, W_\sigma v)$. Let $s \colon \mathbb{R} \to E$ be a curve of shapes,
let $T$ be a real number, and let $X \colon \mathbb{R} \to \mathbb{R}^3$ and
$R \colon \mathbb{R} \to L(\mathbb{R}^3)$. The pair $(X, R)$ solves the swimming kinematics
along $s$ on $[0, T]$ when $X$ and $R$ are continuous on $[0, T]$ and, for every $t$ with
$0 < t < T$, both are differentiable at $t$ with
$$\dot X(t) = R(t) \, U_{s(t)} \dot s(t), \qquad \dot R(t) = R(t) \circ W_{s(t)} \dot s(t),$$
where $\dot s(t)$ is the derivative of $s$ at $t$, taken to be $0$ where $s$ is not
differentiable. No orthogonality is required of $R(t)$ and no skew-symmetry of $W_\sigma v$.

Source: A. Shapere and F. Wilczek, *Geometry of self-propulsion at low Reynolds number*,
J. Fluid Mech. 198 (1989), 557–585 (not read; unverified), state that the motion of a deforming
swimmer is governed by a connection on shape space, a gauge field in their terms; the equations
above are meant to follow that description. For planar swimmers with two shape parameters,
J. E. Avron and O. Raz, *A geometric theory of swimming: Purcell's swimmer and its symmetrized
cousin*, arXiv:0712.2047v1, Section 3, Eqs. (3.1)–(3.3), write the change in position and
orientation as linear in the change of shape; in a homogeneous and isotropic fluid its coefficients
are coefficients that depend on the shape alone, turned by the rotation that gives the orientation
of the swimmer. In the same section they call the choice of the reference point of the swimmer a
choice of gauge, in the terminology of Shapere and Wilczek. The general form above, on a real
normed shape space and with $R(t)$ an arbitrary linear operator, is chosen here.
-/
def SolvesSwimmingKinematics
    (A : E → E →L[ℝ] (EuclideanSpace ℝ (Fin 3) ×
      (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))))
    (s : ℝ → E) (T : ℝ) (X : ℝ → EuclideanSpace ℝ (Fin 3))
    (R : ℝ → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) : Prop :=
  ContinuousOn X (Set.Icc 0 T) ∧ ContinuousOn R (Set.Icc 0 T) ∧
    ∀ t ∈ Set.Ioo 0 T,
      HasDerivAt X (R t (A (s t) (deriv s t)).1) t ∧
      HasDerivAt R ((R t).comp (A (s t) (deriv s t)).2) t

/-- **Purcell's scallop theorem and reparametrization invariance, as a statement to prove.**

Let $E$ be a real normed vector space. Write $\mathbb{R}^3$ for three-dimensional Euclidean space
and $L(\mathbb{R}^3)$ for the space of linear operators on $\mathbb{R}^3$. Let $A$ assign to
every $\sigma \in E$ a continuous linear map
$A_\sigma \colon E \to \mathbb{R}^3 \times L(\mathbb{R}^3)$, written
$A_\sigma v = (U_\sigma v, W_\sigma v)$, such that $\sigma \mapsto A_\sigma$ is continuous for the
operator norm. For a curve $s \colon \mathbb{R} \to E$ and a real number $T$, say that
$X \colon \mathbb{R} \to \mathbb{R}^3$ and $R \colon \mathbb{R} \to L(\mathbb{R}^3)$ solve the
swimming kinematics along $s$ on $[0, T]$ when $X$ and $R$ are continuous on $[0, T]$ and, for
every $t$ with $0 < t < T$, both are differentiable at $t$ with
$\dot X(t) = R(t) \, U_{s(t)} \dot s(t)$ and $\dot R(t) = R(t) \circ W_{s(t)} \dot s(t)$, where
$\dot s(t)$ is the derivative of $s$ at $t$, taken to be $0$ where $s$ is not differentiable.
Then:

1. (Reparametrization invariance.) Let $\sigma \colon \mathbb{R} \to E$ and
   $\varphi \colon \mathbb{R} \to \mathbb{R}$ be continuously differentiable with
   $\varphi(0) = 0$, and let $T_1$ and $T_2$ be real numbers such that $\varphi$ maps
   $[0, T_2]$ into $[0, T_1]$. If $(X_1, R_1)$ solves the swimming kinematics along $\sigma$ on
   $[0, T_1]$, $(X_2, R_2)$ solves them along $\sigma \circ \varphi$ on $[0, T_2]$,
   $X_2(0) = X_1(0)$ and $R_2(0) = R_1(0)$, then $X_2(\tau) = X_1(\varphi(\tau))$ and
   $R_2(\tau) = R_1(\varphi(\tau))$ for every $\tau \in [0, T_2]$.
2. (Scallop theorem.) Let $\sigma \colon \mathbb{R} \to E$ and
   $\theta \colon \mathbb{R} \to \mathbb{R}$ be continuously differentiable, and let $T \ge 0$
   with $\theta(T) = \theta(0)$. If $(X, R)$ solves the swimming kinematics along
   $\sigma \circ \theta$ on $[0, T]$, then $X(T) = X(0)$ and $R(T) = R(0)$.

Source: E. M. Purcell, *Life at low Reynolds number*, Amer. J. Phys. 45 (1977), 3–11, p. 5 and
Figs. 5–7. Purcell argues there that at low Reynolds number the motion produced by a change of
shape depends only on the succession of shapes, not on how fast it is run through or in which
direction of time, so that a swimmer that changes shape and then runs back through the same shapes
in reverse order ends where it began; a body with one degree of freedom, such as his one-hinged
scallop, can move in no other way. E. Lauga and T. R. Powers, *The hydrodynamics of swimming
microorganisms*, Rep. Prog. Phys. 72 (2009), 096601, Section 4.4, pp. 7–9, credit two properties to
Purcell: the distance travelled between two shapes is independent of how fast the shape changes
(Eqs. (14)–(17), p. 8), and a periodic stroke whose shapes are the same run forwards and backwards
gives no net motion, whatever the rates (Eq. (18), p. 8). Their outline proofs treat translations
only, and they say that rotations can be included without difficulty. Part 1 formalizes the first
property, and part 2 the second, in the setting above. A. Shapere and F. Wilczek, *Geometry of
self-propulsion at low Reynolds number*, J. Fluid Mech. 198 (1989), 557–585 (not read; unverified),
state that the motion is governed by a connection on shape space, the setting used here. The
formulation for an arbitrary continuous connection on a real normed space, with rotations, the time
changes allowed (which need not be monotone), and the hypotheses on the curves and on the
solutions, are chosen here.
-/
theorem_wanted scallop_theorem_reparametrization_invariance
    (A : E → E →L[ℝ] (EuclideanSpace ℝ (Fin 3) ×
      (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))))
    (hA : Continuous A) :
    (∀ (σ : ℝ → E) (φ : ℝ → ℝ) (T₁ T₂ : ℝ), ContDiff ℝ 1 σ → ContDiff ℝ 1 φ → φ 0 = 0 →
      Set.MapsTo φ (Set.Icc 0 T₂) (Set.Icc 0 T₁) →
      ∀ (X₁ X₂ : ℝ → EuclideanSpace ℝ (Fin 3))
        (R₁ R₂ : ℝ → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)),
        SolvesSwimmingKinematics A σ T₁ X₁ R₁ →
        SolvesSwimmingKinematics A (σ ∘ φ) T₂ X₂ R₂ →
        X₂ 0 = X₁ 0 → R₂ 0 = R₁ 0 →
        ∀ τ ∈ Set.Icc 0 T₂, X₂ τ = X₁ (φ τ) ∧ R₂ τ = R₁ (φ τ)) ∧
    ∀ (σ : ℝ → E) (θ : ℝ → ℝ) (T : ℝ), ContDiff ℝ 1 σ → ContDiff ℝ 1 θ → 0 ≤ T →
      θ T = θ 0 →
      ∀ (X : ℝ → EuclideanSpace ℝ (Fin 3))
        (R : ℝ → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)),
        SolvesSwimmingKinematics A (σ ∘ θ) T X R → X T = X 0 ∧ R T = R 0

/-- **Holonomy and curvature of the swimming connection, after Shapere and Wilczek, as a statement
to prove.**

Let $E$ be a real normed vector space. Write $\mathbb{R}^3$ for three-dimensional Euclidean space
and $L(\mathbb{R}^3)$ for the space of linear operators on $\mathbb{R}^3$. Let $A$ assign to
every $\sigma \in E$ a continuous linear map
$A_\sigma \colon E \to \mathbb{R}^3 \times L(\mathbb{R}^3)$, written
$A_\sigma v = (U_\sigma v, W_\sigma v)$, such that $\sigma \mapsto A_\sigma$ is twice continuously
differentiable. On $\mathbb{R}^3 \times L(\mathbb{R}^3)$ define the bracket
$$[(U_1, W_1), (U_2, W_2)] = (W_1 U_2 - W_2 U_1, \; W_1 \circ W_2 - W_2 \circ W_1),$$
and define the curvature of $A$ at $\sigma \in E$ on the directions $v, w \in E$ by
$$F_\sigma(v, w) = (DA)_\sigma(v)(w) - (DA)_\sigma(w)(v) + [A_\sigma v, A_\sigma w],$$
where $(DA)_\sigma$ is the derivative of $\sigma \mapsto A_\sigma$ at $\sigma$, so that
$(DA)_\sigma(v)$ is a continuous linear map from $E$ to $\mathbb{R}^3 \times L(\mathbb{R}^3)$.
For a curve $s \colon \mathbb{R} \to E$ and a real number $T$, say that
$X \colon \mathbb{R} \to \mathbb{R}^3$ and $R \colon \mathbb{R} \to L(\mathbb{R}^3)$ solve the
swimming kinematics along $s$ on $[0, T]$ when $X$ and $R$ are continuous on $[0, T]$ and, for
every $t$ with $0 < t < T$, both are differentiable at $t$ with
$\dot X(t) = R(t) \, U_{s(t)} \dot s(t)$ and $\dot R(t) = R(t) \circ W_{s(t)} \dot s(t)$, where
$\dot s(t)$ is the derivative of $s$ at $t$, taken to be $0$ where $s$ is not differentiable.
Then:

1. (Flat connections.) Suppose that $F_\sigma(v, w) = 0$ for all $\sigma, v, w \in E$. Let
   $\gamma \colon \mathbb{R} \to E$ be continuously differentiable and let $T \ge 0$ with
   $\gamma(T) = \gamma(0)$. If $(X, R)$ solves the swimming kinematics along $\gamma$ on
   $[0, T]$, then $X(T) = X(0)$ and $R(T) = R(0)$.
2. (Small strokes.) Let $s_0 \in E$, let $\gamma \colon \mathbb{R} \to E$ be continuously
   differentiable, let $T \ge 0$ with $\gamma(T) = \gamma(0)$, and let $X_0 \in \mathbb{R}^3$ and
   $R_0 \in L(\mathbb{R}^3)$. Suppose that for every real $\varepsilon$ the pair
   $(X_\varepsilon, R_\varepsilon)$ solves the swimming kinematics along the stroke
   $t \mapsto s_0 + \varepsilon \gamma(t)$ on $[0, T]$, with $X_\varepsilon(0) = X_0$ and
   $R_\varepsilon(0) = R_0$. Put
   $$K = (K_1, K_2) = \frac{1}{2} \int_0^T F_{s_0}(\gamma(t), \dot\gamma(t)) \, dt.$$
   Then
   $$X_\varepsilon(T) = X_0 + \varepsilon^2 R_0 K_1 + O(\varepsilon^3), \qquad
     R_\varepsilon(T) = R_0 + \varepsilon^2 \, R_0 \circ K_2 + O(\varepsilon^3)$$
   as $\varepsilon \to 0$, where a function $f$ of $\varepsilon$ is $O(\varepsilon^3)$ when there
   are $C$ and $\delta > 0$ with $\|f(\varepsilon)\| \le C |\varepsilon|^3$ whenever
   $|\varepsilon| < \delta$, using the operator norm on $L(\mathbb{R}^3)$.

Source: A. Shapere and F. Wilczek, *Geometry of self-propulsion at low Reynolds number*,
J. Fluid Mech. 198 (1989), 557–585 (not read; unverified), as cited in Avron and Raz (below,
Sections 1 and 2) and in Lauga and Powers (below, Section 4.4, p. 8, reference [75]). Shapere and
Wilczek state that the motion of a swimmer is governed by a connection on shape space, a gauge
field in their terms, whose curvature gives the net motion of small closed strokes; parts 1 and 2
are attributed to them as claims that have not been checked against their paper. J. E. Avron and
O. Raz, *A geometric theory of swimming: Purcell's swimmer and its symmetrized cousin*,
arXiv:0712.2047v1, credit the notion of swimming curvature to Shapere and Wilczek (Sections 1 and
2). For planar swimmers with two shape parameters they state that integrating the equations of
motion in the frame of the swimmer around a small closed stroke gives a net motion equal to a
curvature times the area element, this curvature having the structure of a field strength in
non-abelian gauge theory (Section 3, Eqs. (3.9)–(3.10)), and that when the curvature is abelian,
Stokes' theorem gives the motion over a whole stroke as the integral of the curvature over the
region the stroke encloses (Section 2, Eq. (2.6), and Section 3). E. Lauga and T. R. Powers, *The
hydrodynamics of swimming microorganisms*, Rep. Prog. Phys. 72 (2009), 096601, Section 4.4, p. 8,
cite Shapere and Wilczek among the works that treat swimming at low Reynolds number geometrically.
The formulation for a twice continuously differentiable connection on a real normed space, the sign
conventions of the bracket and of the curvature, and the form of the error terms are chosen here.
-/
theorem_wanted shapere_wilczek_holonomy_curvature
    (A : E → E →L[ℝ] (EuclideanSpace ℝ (Fin 3) ×
      (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))))
    (hA : ContDiff ℝ 2 A) :
    let rigidLie : EuclideanSpace ℝ (Fin 3) ×
          (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) →
        EuclideanSpace ℝ (Fin 3) ×
          (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) →
        EuclideanSpace ℝ (Fin 3) ×
          (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :=
      fun a b => (a.2 b.1 - b.2 a.1, a.2.comp b.2 - b.2.comp a.2)
    let F : E → E → E → EuclideanSpace ℝ (Fin 3) ×
        (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :=
      fun σ v w => fderiv ℝ A σ v w - fderiv ℝ A σ w v + rigidLie (A σ v) (A σ w)
    ((∀ σ v w : E, F σ v w = 0) →
      ∀ (γ : ℝ → E) (T : ℝ), ContDiff ℝ 1 γ → 0 ≤ T → γ T = γ 0 →
      ∀ (X : ℝ → EuclideanSpace ℝ (Fin 3))
        (R : ℝ → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)),
        SolvesSwimmingKinematics A γ T X R → X T = X 0 ∧ R T = R 0) ∧
    ∀ (s₀ : E) (γ : ℝ → E) (T : ℝ), ContDiff ℝ 1 γ → 0 ≤ T → γ T = γ 0 →
      ∀ (X₀ : EuclideanSpace ℝ (Fin 3))
        (R₀ : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
        (X : ℝ → ℝ → EuclideanSpace ℝ (Fin 3))
        (R : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)),
        (∀ ε : ℝ, SolvesSwimmingKinematics A (fun t => s₀ + ε • γ t) T (X ε) (R ε) ∧
          X ε 0 = X₀ ∧ R ε 0 = R₀) →
        let K := (1 / 2 : ℝ) • (∫ t in (0 : ℝ)..T, F s₀ (γ t) (deriv γ t))
        (fun ε : ℝ => X ε T - (X₀ + (ε ^ 2) • R₀ K.1)) =O[𝓝 0] (fun ε : ℝ => ε ^ 3) ∧
        (fun ε : ℝ => R ε T - (R₀ + (ε ^ 2) • R₀.comp K.2)) =O[𝓝 0] (fun ε : ℝ => ε ^ 3)

/-! ## Taylor's swimming sheet -/

/-- **The swimming speed of G. I. Taylor's swimming sheet, as a statement to prove.**

Fix real numbers $\omega$, $k$ and $t$ with $k > 0$, and write $\theta(x) = kx - \omega t$. For a
function $\psi$ of the plane coordinates $(x, y)$ write
$$\Delta^2 \psi = \frac{\partial^4 \psi}{\partial x^4}
  + 2 \, \frac{\partial^2}{\partial x^2} \Bigl( \frac{\partial^2 \psi}{\partial y^2} \Bigr)
  + \frac{\partial^4 \psi}{\partial y^4}.$$
Let
$$\psi_1(x, y) = \frac{\omega}{k} (1 + k y) \, e^{-k y} \sin \theta(x), \qquad
  \Psi_2(x, y) = \frac{\omega k}{2} \, y \, \bigl( 1 - e^{-2 k y} \cos 2 \theta(x) \bigr).$$
Call a function $\psi_2 \colon \mathbb{R}^2 \to \mathbb{R}$ an admissible second-order stream
function when all of the following hold:

- $\psi_2$ is four times continuously differentiable on $\mathbb{R}^2$;
- $\psi_2(x + 2\pi / k, y) = \psi_2(x, y)$ for all real $x$ and $y$;
- $\Delta^2 \psi_2(x, y) = 0$ for all real $x$ and all $y > 0$;
- there is a constant $C$ with $|\partial \psi_2 / \partial x \, (x, y)| \le C$ and
  $|\partial \psi_2 / \partial y \, (x, y)| \le C$ for all real $x$ and all $y \ge 0$;
- for every real $x$,
  $$\frac{\partial \psi_2}{\partial y}(x, 0)
      = -\sin \theta(x) \, \frac{\partial^2 \psi_1}{\partial y^2}(x, 0), \qquad
    \frac{\partial \psi_2}{\partial x}(x, 0)
      = -\sin \theta(x) \, \frac{\partial}{\partial y}
        \Bigl( \frac{\partial \psi_1}{\partial x} \Bigr)(x, 0).$$

Then:

1. (First order.) $\Delta^2 \psi_1(x, y) = 0$ for all real $x$ and all $y > 0$. For every real
   $x$, the function $y \mapsto \psi_1(x, y)$ is differentiable at $0$ with derivative $0$, the
   function $\xi \mapsto \psi_1(\xi, 0)$ is differentiable at $x$ with derivative
   $\omega \cos \theta(x)$, and $\partial \psi_1 / \partial y \, (x, y) \to 0$ as $y \to \infty$.
2. (Second order, existence.) $\Psi_2$ is an admissible second-order stream function.
3. (Second order, swimming speed.) For every admissible second-order stream function $\psi_2$
   and every real $x$, $\partial \psi_2 / \partial y \, (x, y) \to \omega k / 2$ as
   $y \to \infty$.

Source: G. I. Taylor, *Analysis of the swimming of microscopic organisms*, Proc. R. Soc. Lond. A
209 (1951), 447–461. Taylor takes the sheet $y = b \sin(kx - \sigma t)$, in axes that move with
the mean position of its material points (Eq. (1), p. 449), and a stream function satisfying the
biharmonic equation (Eqs. (3)–(4), pp. 449–450). His first-order solution (Eqs. (5)–(10),
p. 450) is, with $\sigma = \omega$, the function $-b \, \psi_1$, his stream function having the
sign opposite to the one used here, and it gives no flow at infinity at that order (Eq. (9)). He
then takes the sheet to be inextensible (p. 452) and carries the expansion to fourth order in
$b k$; the leading term of his swimming speed is $\omega k b^2 / 2$, against the direction of the
waves (Eq. (34), p. 454, and p. 455). E. Lauga and T. R. Powers, *The hydrodynamics of swimming
microorganisms*, Rep. Prog. Phys. 72 (2009), 096601, Section 5.1, p. 9, review the calculation
for a sheet whose material points move only vertically: no slip on the sheet (Eq. (21)), an
unknown uniform flow at infinity (Eq. (22)) and an expansion in $b k$ give the swimming velocity
$-\omega k b^2 / 2$ along the direction of the waves (Eq. (23)), and they note that this leading
term is the same for an inextensible sheet. E. Lauga, *Propulsion in a viscoelastic fluid*,
Phys. Fluids 19 (2007), 083104, uses the sign convention for the stream function used here and
units with $k = \omega = 1$; in those units its no-slip conditions on $y = 0$ at first and second
order are the conditions above (Section II A, Eqs. (4b) and (5b), p. 083104-3), and its
first-order stream function, the same as for a Newtonian fluid, is $\psi_1$ (Section III B,
Eq. (14), p. 083104-4). As there, $b \psi_1 + b^2 \psi_2$ is meant as the stream function to
second order in $b$, and $b^2$ times the limit in part 3 as the horizontal velocity of the fluid
far from the sheet in the frame of the sheet, which is minus the swimming velocity (Eqs. (22)–(23)
of Lauga and Powers). The function $\Psi_2$ is written in none of these works; it is supplied with
this statement. The admissibility conditions other than the boundary conditions, and the
uniqueness form of part 3, are chosen here.
-/
theorem_wanted taylor_swimming_sheet (ω k t : ℝ) (hk : 0 < k) :
    let biharmonic : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ := fun ψ x y =>
      iteratedDeriv 4 (fun x' => ψ x' y) x +
        2 * iteratedDeriv 2 (fun x' => iteratedDeriv 2 (fun y' => ψ x' y') y) x +
        iteratedDeriv 4 (fun y' => ψ x y') y
    let ψ₁ : ℝ → ℝ → ℝ := fun x y =>
      ω / k * (1 + k * y) * Real.exp (-(k * y)) * Real.sin (k * x - ω * t)
    let taylorψ₂ : ℝ → ℝ → ℝ := fun x y =>
      ω * k / 2 * y * (1 - Real.exp (-(2 * k * y)) * Real.cos (2 * (k * x - ω * t)))
    let IsSecondOrderStream : (ℝ → ℝ → ℝ) → Prop := fun ψ₂ =>
      ContDiff ℝ 4 (Function.uncurry ψ₂) ∧
      (∀ x y : ℝ, ψ₂ (x + 2 * Real.pi / k) y = ψ₂ x y) ∧
      (∀ x y : ℝ, 0 < y → biharmonic ψ₂ x y = 0) ∧
      (∃ C : ℝ, ∀ x y : ℝ, 0 ≤ y →
        |deriv (fun x' => ψ₂ x' y) x| ≤ C ∧ |deriv (fun y' => ψ₂ x y') y| ≤ C) ∧
      ∀ x : ℝ,
        deriv (fun y => ψ₂ x y) 0 =
          -Real.sin (k * x - ω * t) * deriv (fun y => deriv (fun y' => ψ₁ x y') y) 0 ∧
        deriv (fun x' => ψ₂ x' 0) x =
          -Real.sin (k * x - ω * t) * deriv (fun y => deriv (fun x' => ψ₁ x' y) x) 0
    ((∀ x y : ℝ, 0 < y → biharmonic ψ₁ x y = 0) ∧
      (∀ x : ℝ, HasDerivAt (fun y => ψ₁ x y) 0 0) ∧
      (∀ x : ℝ, HasDerivAt (fun x' => ψ₁ x' 0) (ω * Real.cos (k * x - ω * t)) x) ∧
      ∀ x : ℝ, Tendsto (fun y => deriv (fun y' => ψ₁ x y') y) atTop (𝓝 0)) ∧
    IsSecondOrderStream taylorψ₂ ∧
    ∀ ψ₂ : ℝ → ℝ → ℝ, IsSecondOrderStream ψ₂ →
      ∀ x : ℝ, Tendsto (fun y => deriv (fun y' => ψ₂ x y') y) atTop (𝓝 (ω * k / 2))

end WantedExt.Biology.LowReynoldsBiologicalLocomotionWanted

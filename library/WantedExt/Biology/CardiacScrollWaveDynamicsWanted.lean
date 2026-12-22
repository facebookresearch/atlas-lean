/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Cardiac scroll-wave filaments: tension, collapse and lengthening

A scroll wave in a three-dimensional excitable medium, such as a model of cardiac tissue, rotates
around a curve called its filament. Two statements to prove concern a filament that moves by
Keener's law for an untwisted filament: the part of the filament velocity normal to the filament
equals $\alpha K + \beta\,(T \times K)$, where $T$ is the unit tangent, $K$ the curvature vector,
$\times$ the cross product of $\mathbb{R}^3$, $\alpha$ a real coefficient called the filament
tension and $\beta$ a second real coefficient.

1. **Filament tension law.** The first statement asks to prove that the length $L(t)$ of a
   closed filament that moves by the law satisfies $L'(t) = -\alpha \int \kappa^2\,ds$, where
   $\kappa = |K|$ is the curvature and $s$ is arc length; that $L$ decreases strictly when
   $\alpha > 0$ and increases strictly when $\alpha < 0$; that for $t \le t'$,
   $L(t')^2 \le L(t)^2 - 8\pi^2\alpha\,(t' - t)$ when $\alpha > 0$, with the reverse inequality
   when $\alpha < 0$; and that when $\alpha > 0$ the time interval on which the hypotheses hold
   ends at most $L(t)^2/(8\pi^2\alpha)$ after $t$.
2. **Collapse and drift of scroll rings.** The second statement asks to prove that a circular
   ring of radius $\rho(t)$ at height $\zeta(t)$ moves by the law exactly when
   $\rho' = -\alpha/\rho$ and $\zeta' = \beta/\rho$; that then
   $\rho(t')^2 = \rho(t)^2 - 2\alpha\,(t' - t)$; and that when $\alpha > 0$ the time interval on
   which the hypotheses hold ends at most $\rho(t)^2/(2\alpha)$ after $t$.

Twist of the scroll wave around its filament is not modeled. The derivation of the law from a
reaction–diffusion equation, and any formula for the coefficients $\alpha$ and $\beta$, are not
stated here. Each declaration below gives the sources of its parts, with locators, and says
which parts no source states.

## References

- J. P. Keener, *The dynamics of three-dimensional scroll waves in excitable media*, Physica D
  31 (1988), 269–276 (only the abstract, p. 269, read).
- V. N. Biktashev, A. V. Holden and H. Zhang, *Tension of organizing filaments of scroll waves*,
  Phil. Trans. R. Soc. Lond. A 347 (1994), 611–630 (§1, p. 613; §2, p. 615; §3, Eqs. (3.25)
  to (3.28), p. 617; §4, Eqs. (4.1) to (4.4), pp. 618–619).
- V. N. Biktashev, *Scroll wave turbulence*, Scholarpedia 9(3) (2014), 1835,
  doi:10.4249/scholarpedia.1835, revision 143315 (section The concept of filament tension,
  Eqs. (3) to (5)).
- J. F. Totz, H. Engel and O. Steinbock, *Spatial confinement causes lifetime enhancement and
  expansion of vortex rings with positive filament tension*, New J. Phys. 17 (2015), 093043
  (§1, §3 and §4, Eq. (2), numbered as in the accepted manuscript posted by the publisher).
- J. Szenthe, *On the total curvature of closed curves in Riemannian manifolds*, Publ. Math.
  Debrecen 15 (1968), 99–105 (p. 99).
- W. Fenchel, *Über Krümmung und Windung geschlossener Raumkurven*, Math. Ann. 101 (1929),
  238–252 (not read; unverified).
-/

@[expose] public section

namespace WantedExt.Biology.CardiacScrollWaveDynamicsWanted

/-! ## Keener's law -/

/-- **Keener's filament-motion law for an untwisted filament.**

Let $\gamma(t, u) \in \mathbb{R}^3$ be the point with parameter $u \in \mathbb{R}$ of a curve
that moves with time $t \in \mathbb{R}$, and let $\alpha$ and $\beta$ be real numbers. Write
$\partial_u$ and $\partial_t$ for the derivatives with respect to the parameter and to time,
$|\cdot|$ for the Euclidean norm, $\cdot$ for the dot product and $\times$ for the cross product
of $\mathbb{R}^3$. At a time $t$ and a parameter $u$ put
$$T(v) = \frac{\partial_u \gamma(t, v)}{|\partial_u \gamma(t, v)|} \quad (v \in \mathbb{R}),
\qquad K = \frac{\partial_u T(u)}{|\partial_u \gamma(t, u)|}, \qquad
V = \partial_t \gamma(t, u),$$
the unit tangent at time $t$, pointing in the direction of increasing parameter, the curvature
vector at $u$ and the velocity at $u$. A derivative that does not exist is taken to be $0$, and
a vector divided by $0$ is taken to be $0$. The curve satisfies Keener's law with coefficients
$\alpha$ and $\beta$ at time $t$ and parameter $u$ when
$$V - (V \cdot T(u))\,T(u) = \alpha K + \beta\,(T(u) \times K).$$

Source: V. N. Biktashev, *Scroll wave turbulence*, Scholarpedia 9(3) (2014), 1835,
doi:10.4249/scholarpedia.1835, revision 143315, section The concept of filament tension, Eq. (3):
for small curvature and small twist, the time derivative of the filament position is, to lowest
order, $\alpha$ times its second arc-length derivative plus $\beta$ times the cross product of its
first and second arc-length derivatives, which is $\alpha K + \beta\,(T \times K)$ in the notation
above, for a parametrization in which each point moves at right angles to the filament; the article
calls $\alpha$ the filament tension and credits the perturbation theory behind the equation to
Yakushevich (1984), Keener (1988) and Biktashev, Holden and Zhang (1994). In V. N. Biktashev, A. V.
Holden and H. Zhang, *Tension of organizing filaments of scroll waves*, Phil. Trans. R. Soc. Lond. A
347 (1994), 611–630, the filament equations (2.10) to (2.12) of §2, pp. 614–615, are presented on p.
615 as the ones Keener obtained; §3, Eq. (3.25), p. 617, finds that several of their coefficients
are zero when the two-dimensional spiral does not meander, which leaves the position equations
(3.27) and (3.28); and §4, Eq. (4.1), p. 618, merges these two into a single equation for the
filament in the same orthogonal parametrization, whose curvature coefficient is named the filament
tension on p. 619. J. P. Keener, *The dynamics of three-dimensional scroll waves in excitable
media*, Physica D 31 (1988), 269–276, states in its abstract, p. 269 (the only part read), that it
derives equations for the motion of the filament and for the twist by multiple-scale perturbation
theory. The following are choices of this formalization: the law constrains only the part of the
velocity normal to the curve, so that any regular parametrization may be used; the orientation of
the curve, which fixes the sign of the term with $\beta$, is that of its parametrization; and a
missing derivative and a division by $0$ are read as above.
-/
def SatisfiesKeenerLaw (α β : ℝ) (γ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) (t u : ℝ) : Prop :=
  let T : ℝ → EuclideanSpace ℝ (Fin 3) := fun v => ‖deriv (γ t) v‖⁻¹ • deriv (γ t) v
  let K : EuclideanSpace ℝ (Fin 3) := ‖deriv (γ t) u‖⁻¹ • deriv T u
  let B : EuclideanSpace ℝ (Fin 3) :=
    WithLp.toLp 2 (crossProduct (WithLp.ofLp (T u)) (WithLp.ofLp K))
  let V : EuclideanSpace ℝ (Fin 3) := deriv (fun s => γ s u) t
  V - inner ℝ V (T u) • T u = α • K + β • B

/-! ## Filament tension: shortening, lengthening and collapse -/

/-- **Filament tension law for closed untwisted filaments, as a statement to prove.**

Let $a, b, \alpha, \beta$ be real numbers and let $\gamma(t, u) \in \mathbb{R}^3$ be the point
with parameter $u \in \mathbb{R}$ of a curve that moves with time $t$. Write $\partial_u$ and
$\partial_t$ for the derivatives with respect to the parameter and to time, $|\cdot|$ for the
Euclidean norm, $\cdot$ for the dot product and $\times$ for the cross product of
$\mathbb{R}^3$, and put
$$T(t, u) = \frac{\partial_u \gamma(t, u)}{|\partial_u \gamma(t, u)|}, \qquad
K(t, u) = \frac{\partial_u T(t, u)}{|\partial_u \gamma(t, u)|}, \qquad
V(t, u) = \partial_t \gamma(t, u),$$
the unit tangent, the curvature vector and the velocity, and
$$L(t) = \int_0^1 |\partial_u \gamma(t, u)|\,du,$$
the length of the curve over one period at time $t$. Assume that:

- $\gamma$ is twice continuously differentiable as a function of $(t, u)$ on the set
  $(a, b) \times \mathbb{R}$;
- for every $t \in (a, b)$ the curve is closed with period $1$, that is
  $\gamma(t, u + 1) = \gamma(t, u)$ for every $u$, and regular, that is
  $\partial_u \gamma(t, u) \neq 0$ for every $u$;
- the curve moves by Keener's law with coefficients $\alpha$ and $\beta$: for every
  $t \in (a, b)$ and every $u$,
  $$V - (V \cdot T)\,T = \alpha K + \beta\,(T \times K),$$
  with every term evaluated at $(t, u)$.

The statement asks to prove that:

1. for every $t \in (a, b)$, $L$ is differentiable at $t$ with
   $$L'(t) = -\alpha \int_0^1 |K(t, u)|^2\,|\partial_u \gamma(t, u)|\,du;$$
2. if $\alpha > 0$, $L$ is strictly decreasing on $(a, b)$;
3. if $\alpha < 0$, $L$ is strictly increasing on $(a, b)$;
4. if $\alpha > 0$, then $L(t')^2 \le L(t)^2 - 8\pi^2\alpha\,(t' - t)$ for all $t \le t'$ in
   $(a, b)$;
5. if $\alpha < 0$, then $L(t)^2 - 8\pi^2\alpha\,(t' - t) \le L(t')^2$ for all $t \le t'$ in
   $(a, b)$;
6. if $\alpha > 0$, then $b - t \le L(t)^2/(8\pi^2\alpha)$ for every $t \in (a, b)$.

Source: clauses 1 to 3 rest on V. N. Biktashev, A. V. Holden and H. Zhang, *Tension of organizing
filaments of scroll waves*, Phil. Trans. R. Soc. Lond. A 347 (1994), 611–630, §4, Eqs. (4.3) and
(4.4) and the paragraph after them, p. 618: for a closed filament that moves by their Eq. (4.1), the
derivative of its total length is minus the filament tension times the integral of the squared
curvature with respect to arc length, so a filament that is not straight shortens when the tension
is positive; when the tension is negative they find Eq. (4.1) ill-posed, and the length grows
monotonically along such solutions as exist. Eq. (5) of V. N. Biktashev, *Scroll wave turbulence*,
Scholarpedia 9(3) (2014), 1835, doi:10.4249/scholarpedia.1835, revision 143315, section The concept
of filament tension, gives the same law for closed filaments, with shortening for $\alpha > 0$ and
lengthening for $\alpha < 0$. Both works state the law for a parametrization whose points move at
right angles to the filament, within the validity of the asymptotic theory. The equations of motion
behind it are credited to J. P. Keener, *The dynamics of three-dimensional scroll waves in excitable
media*, Physica D 31 (1988), 269–276, as cited in Biktashev, Holden and Zhang (1994), §2, p. 615; of
Keener's paper only the abstract, p. 269, was read. The hypotheses, the parametrization with period
$1$ and the law imposed on the normal part of the velocity are this formalization's. Neither work
states clauses 4 to 6. Fenchel's theorem, cited as background for them, says that a closed curve in
Euclidean space has total curvature at least $2\pi$; it is credited to W. Fenchel, *Über Krümmung
und Windung geschlossener Raumkurven*, Math. Ann. 101 (1929), 238–252 (not read; unverified), as
stated and cited in J. Szenthe, *On the total curvature of closed curves in Riemannian manifolds*,
Publ. Math. Debrecen 15 (1968), 99–105, p. 99.
-/
theorem_wanted filament_tension_length_law
    (α β a b : ℝ) (γ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3))
    (hγ : ContDiffOn ℝ 2 (Function.uncurry γ) (Set.Ioo a b ×ˢ Set.univ))
    (hper : ∀ t ∈ Set.Ioo a b, Function.Periodic (γ t) 1)
    (hreg : ∀ t ∈ Set.Ioo a b, ∀ u : ℝ, deriv (γ t) u ≠ 0)
    (hlaw : ∀ t ∈ Set.Ioo a b, ∀ u : ℝ, SatisfiesKeenerLaw α β γ t u) :
    let T : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun t u =>
      ‖deriv (γ t) u‖⁻¹ • deriv (γ t) u
    let K : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun t u =>
      ‖deriv (γ t) u‖⁻¹ • deriv (T t) u
    let L : ℝ → ℝ := fun t => ∫ u in (0 : ℝ)..1, ‖deriv (γ t) u‖
    (∀ t ∈ Set.Ioo a b, HasDerivAt L
      (-(α * ∫ u in (0 : ℝ)..1, ‖K t u‖ ^ 2 * ‖deriv (γ t) u‖)) t) ∧
    (0 < α → StrictAntiOn L (Set.Ioo a b)) ∧
    (α < 0 → StrictMonoOn L (Set.Ioo a b)) ∧
    (0 < α → ∀ t ∈ Set.Ioo a b, ∀ t' ∈ Set.Ioo a b, t ≤ t' →
      L t' ^ 2 ≤ L t ^ 2 - 8 * Real.pi ^ 2 * α * (t' - t)) ∧
    (α < 0 → ∀ t ∈ Set.Ioo a b, ∀ t' ∈ Set.Ioo a b, t ≤ t' →
      L t ^ 2 - 8 * Real.pi ^ 2 * α * (t' - t) ≤ L t' ^ 2) ∧
    (0 < α → ∀ t ∈ Set.Ioo a b, b - t ≤ L t ^ 2 / (8 * Real.pi ^ 2 * α))

/-! ## Scroll rings -/

/-- **Collapse and drift of untwisted scroll rings, as a statement to prove.**

Let $a, b, \alpha, \beta$ be real numbers and let $\rho$ and $\zeta$ be real functions of a
real variable, differentiable at every point of $(a, b)$, with $\rho(t) > 0$ for every
$t \in (a, b)$. Consider the circular ring of radius $\rho(t)$ in the horizontal plane at height
$\zeta(t)$, centered on the vertical axis and parametrized counterclockwise with period $1$:
$$R(t, u) = \bigl(\rho(t) \cos 2\pi u,\ \rho(t) \sin 2\pi u,\ \zeta(t)\bigr) \in \mathbb{R}^3
\qquad (t, u \in \mathbb{R}).$$
Write $\partial_u$ and $\partial_t$ for the derivatives with respect to the parameter $u$ and
to time $t$, $|\cdot|$ for the Euclidean norm, $\cdot$ for the dot product and $\times$ for the
cross product of $\mathbb{R}^3$, and put
$$T = \frac{\partial_u R}{|\partial_u R|}, \qquad K = \frac{\partial_u T}{|\partial_u R|},
\qquad V = \partial_t R,$$
the unit tangent, the curvature vector and the velocity of the ring, all functions of $(t, u)$.
Say that the ring moves by Keener's law with coefficients $\alpha$ and $\beta$ at $(t, u)$ when
$$V - (V \cdot T)\,T = \alpha K + \beta\,(T \times K)$$
with every term evaluated at $(t, u)$. The statement asks to prove that:

1. the ring moves by Keener's law at every $t \in (a, b)$ and every $u \in \mathbb{R}$ if and
   only if $\rho'(t) = -\alpha/\rho(t)$ and $\zeta'(t) = \beta/\rho(t)$ for every
   $t \in (a, b)$;
2. if $\rho'(t) = -\alpha/\rho(t)$ and $\zeta'(t) = \beta/\rho(t)$ for every $t \in (a, b)$,
   then:
   - for all $t, t' \in (a, b)$, $\rho(t')^2 = \rho(t)^2 - 2\alpha\,(t' - t)$ and
     $\alpha\,(\zeta(t') - \zeta(t)) = \beta\,(\rho(t) - \rho(t'))$;
   - if $\alpha > 0$, $\rho$ is strictly decreasing on $(a, b)$ and
     $b - t \le \rho(t)^2/(2\alpha)$ for every $t \in (a, b)$;
   - if $\alpha < 0$, $\rho$ is strictly increasing on $(a, b)$.

Source: J. F. Totz, H. Engel and O. Steinbock, *Spatial confinement causes lifetime enhancement and
expansion of vortex rings with positive filament tension*, New J. Phys. 17 (2015), 093043, §4, Eq.
(2), describe a scroll ring in a medium without boundaries by $dR/dt = -\alpha/R$ for its radius $R$
and $dz/dt = \beta/R$ for its position $z$ along its axis, with $\alpha$ the filament tension, and
credit these equations to three earlier works, Biktashev, Holden and Zhang (1994) among them; they
are the two equations of clause 1. In §1 and §3 the same paper states that, for $\alpha > 0$, the
radius follows $R(t) = \sqrt{R_0^2 - 2\alpha t}$, where $R_0$ is the initial radius, and that the
ring disappears after the time $R_0^2/(2\alpha)$; for $\alpha > 0$ these match the first identity
and the time bound of clause 2. Section and equation numbers are those of the accepted manuscript
posted by the publisher. V. N. Biktashev, A. V. Holden and H. Zhang, *Tension of organizing
filaments of scroll waves*, Phil. Trans. R. Soc. Lond. A 347 (1994), 611–630, §1, p. 613, say that
the filament tension agrees numerically with the factor relating how fast the radius of an untwisted
circular filament changes to the reciprocal of that radius. J. P. Keener, *The dynamics of
three-dimensional scroll waves in excitable media*, Physica D 31 (1988), 269–276, states in its
abstract, p. 269 (the only part read), that it applies its filament equations to a circular filament
with evenly spread twist to find whether the ring shrinks or grows and how it drifts along its axis.
The parametrization of the ring and its counterclockwise orientation, which fixes the sign of
$\beta$ in clause 1, the equivalence of clause 1 with the law at every point of the ring, the
relation between $\zeta$ and $\rho$ and the monotonicity in clause 2 are not taken from these works.
-/
theorem_wanted scroll_ring_collapse_and_drift
    (α β a b : ℝ) (ρ ζ : ℝ → ℝ) (hρ : ∀ t ∈ Set.Ioo a b, 0 < ρ t)
    (hρd : ∀ t ∈ Set.Ioo a b, DifferentiableAt ℝ ρ t)
    (hζd : ∀ t ∈ Set.Ioo a b, DifferentiableAt ℝ ζ t) :
    let R : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun t u =>
      !₂[ρ t * Real.cos (2 * Real.pi * u), ρ t * Real.sin (2 * Real.pi * u), ζ t]
    ((∀ t ∈ Set.Ioo a b, ∀ u : ℝ, SatisfiesKeenerLaw α β R t u) ↔
      ∀ t ∈ Set.Ioo a b, HasDerivAt ρ (-α / ρ t) t ∧ HasDerivAt ζ (β / ρ t) t) ∧
    ((∀ t ∈ Set.Ioo a b, HasDerivAt ρ (-α / ρ t) t ∧ HasDerivAt ζ (β / ρ t) t) →
      (∀ t ∈ Set.Ioo a b, ∀ t' ∈ Set.Ioo a b,
        ρ t' ^ 2 = ρ t ^ 2 - 2 * α * (t' - t) ∧ α * (ζ t' - ζ t) = β * (ρ t - ρ t')) ∧
      (0 < α → StrictAntiOn ρ (Set.Ioo a b) ∧
        ∀ t ∈ Set.Ioo a b, b - t ≤ ρ t ^ 2 / (2 * α)) ∧
      (α < 0 → StrictMonoOn ρ (Set.Ioo a b)))

end WantedExt.Biology.CardiacScrollWaveDynamicsWanted

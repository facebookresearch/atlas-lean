# Lift coefficient and zero-lift angle of a thin cambered airfoil

Let $c > 0$, $U > 0$, $\alpha \in \mathbb{R}$, the camber line $Z$, its coefficients $A_0, A_1, \dots, A_N$ and the
vortex-sheet strength $\gamma$ be as in the
[Fourier-series solution of the thin-airfoil equation](fourier-solution-of-the-thin-airfoil-equation.md), and let
$\rho > 0$ be the density of the fluid. Define the load on the sheet as $\Delta p(x) = \rho U \gamma(x)$, the
pressure below the sheet minus the pressure above it in the linearized theory, and the lift per unit span as
$L' = \int_0^c \Delta p(x)\,dx$. Then $L' = \rho U \Gamma$, where the circulation of the sheet is

$$
\Gamma = \int_0^c \gamma(x)\,dx = \pi c U \left(A_0 + \tfrac12 A_1\right),
$$

and the lift coefficient is

$$
c_l = \frac{L'}{\tfrac12 \rho U^2 c} = \pi\,(2A_0 + A_1) = 2\pi\,(\alpha - \alpha_{L=0}), \qquad
\alpha_{L=0} = \frac1\pi \int_0^\pi Z'\!\left(\tfrac c2 (1 - \cos\theta_0)\right) (1 - \cos\theta_0)\,d\theta_0 .
$$

The zero-lift angle $\alpha_{L=0}$ depends on the camber line alone, so that $dc_l/d\alpha = 2\pi$ for every such
camber line. For a symmetric airfoil, $Z = 0$, the zero-lift angle is $0$ and $c_l = 2\pi\alpha$.

## Context

For the flat plate given by the Joukowski map, with the Kutta circulation, the exact potential-flow lift coefficient
is on the page
[Kutta–Joukowski lift and thin-airfoil lift coefficient](../../../not-yet-classified/part-04/ideal-airfoil-models/signed-lift-lift-coefficient-kutta.md).

## Depends on

- [Fourier-series solution of the thin-airfoil equation](fourier-solution-of-the-thin-airfoil-equation.md)
- [Thin-airfoil boundary-value problem](thin-airfoil-boundary-problem.md): the circulation $\Gamma$ of the sheet

## Proof depends on

- [Change of variables in the Lebesgue integral on the line](../../../../Analysis/real-functions/integration/change-of-variables-on-an-interval.md):
  with $x = \tfrac c2 (1 - \cos\theta)$, $dx = \tfrac c2 \sin\theta\,d\theta$, the circulation is
  $cU\bigl(A_0 \int_0^\pi (1 + \cos\theta)\,d\theta + \sum_{n=1}^{N} A_n \int_0^\pi \sin n\theta \sin\theta\,d\theta\bigr)$.
- [Orthonormality of the sine basis on the unit interval](../../../../Analysis/ordinary-differential-equations/boundary-value-problems-and-sturm-theory/green-s-operator-of-the-dirichlet-laplacian-on-0/sine-product-integral.md):
  after rescaling $\theta = \pi t$, $\int_0^\pi \sin n\theta \sin\theta\,d\theta$ is $\pi/2$ for $n = 1$ and $0$ for
  $n \ge 2$.
- [Integral of a derivative on an ordered interval](../../../../Analysis/real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md):
  $\int_0^\pi (1 + \cos\theta)\,d\theta = \pi$, and, for $n \ge 1$, $\int_0^\pi \cos n\theta\,d\theta = 0$ and
  $\int_0^\pi \cos n\theta \cos\theta\,d\theta$ is $\pi/2$ for $n = 1$ and $0$ for $n \ge 2$ (from
  $\cos n\theta \cos\theta = \tfrac12[\cos(n - 1)\theta + \cos(n + 1)\theta]$). With the cosine sum of the camber
  slope these give $\alpha_{L=0} = B_0 - \tfrac12 A_1$, hence $\alpha - \alpha_{L=0} = A_0 + \tfrac12 A_1$.

## Informally uses

- [The Bernoulli head is constant along a streamline](../../bernoulli-s-theorem-along-a-streamline/bernoulli-along-streamline.md):
  the lecture notes derive the load $\rho U \gamma$ from Bernoulli's equation and the jump of tangential velocity
  across the sheet.
- [General Kutta–Joukowski circulation lift theorem](kutta-joukowski-lift-theorem.md): the lecture notes note that
  $L' = \rho U \Gamma$, with $\Gamma$ counted clockwise, agrees with the Kutta–Joukowski theorem, and Allen applies
  that theorem to the chordwise load.

## Remarks

The source's claims beyond the statement above. The lecture notes cited below compute the pitching moment per unit
span about the leading edge and find, with $A_n = 0$ for $n > N$, the moment coefficient about the quarter-chord
point $c_{m,c/4} = \tfrac\pi4 (A_2 - A_1)$, which does not depend on $\alpha$, so that in this linearized theory
the quarter chord is the aerodynamic centre of every thin airfoil (Lecture 3 notes, pp. 3–4); for a symmetric
airfoil it is $0$
(Lecture 2 notes, p. 5). For the parabolic camber line $Z(x) = 4\varepsilon x (1 - x/c)$ of maximum height
$\varepsilon c$, they find $A_0 = \alpha$, $A_1 = 4\varepsilon$, $A_n = 0$ for $n \ge 2$, hence
$c_l = 2\pi(\alpha + 2\varepsilon)$ and $\alpha_{L=0} = -2\varepsilon$ (Lecture 4 notes, pp. 1–2).

## Sources

- MIT OpenCourseWare, *16.01 Unified Engineering I, II, III & IV*, Fall 2005–Spring 2006, Fluids (16.03–16.04),
  [Lecture 3 notes](https://ocw.mit.edu/courses/16-01-unified-engineering-i-ii-iii-iv-fall-2005-spring-2006/62b032d7387bde66aae5d69be14acd8f_f03_sp.pdf) (PDF of 24 July 2006):
  the circulation and the lift per unit span (pp. 2–3), the lift coefficient $\pi(2A_0 + A_1)$, the zero-lift angle
  and the lift slope $2\pi$ (p. 3). The load $\rho U \gamma$, the lift as its integral over the chord, equal to
  $\rho U \Gamma$, and the symmetric case $c_l = 2\pi\alpha$ are in the
  [Lecture 2 notes](https://ocw.mit.edu/courses/16-01-unified-engineering-i-ii-iii-iv-fall-2005-spring-2006/8526c02c3425c38a434d5c77172c9a6d_f02_sp.pdf) (PDF of 24 July 2006),
  p. 4, and the parabolic camber line in the
  [Lecture 4 notes](https://ocw.mit.edu/courses/16-01-unified-engineering-i-ii-iii-iv-fall-2005-spring-2006/8d40a37bb73f450ae132d53dc4bc8cf7_f04_sp.pdf) (PDF of 24 July 2006), pp. 1–2.
- H. J. Allen, [*General theory of airfoil sections having arbitrary shape or pressure distribution*](https://ntrs.nasa.gov/citations/19930091910),
  NACA Report 833 (1945): the lift as the integral of $\rho V_0\,d\Gamma/dx$ over the chord and the lift
  coefficient, eq. (10), p. 2, with the Kutta condition, eq. (13), p. 2; the Kutta–Joukowski theorem applied to the
  chordwise load, eq. (14), p. 3.

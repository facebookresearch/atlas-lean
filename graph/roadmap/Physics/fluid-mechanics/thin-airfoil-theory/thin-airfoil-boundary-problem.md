# Thin-airfoil boundary-value problem

Thin-airfoil theory models a thin airfoil at a small angle of attack by one vortex sheet laid along its chord, and
imposes on the chord itself that the flow be parallel to the mean camber line. This page defines the resulting
problem for the strength of the sheet.

Let $c > 0$ be the chord, $U > 0$ the free-stream speed and $\alpha \in \mathbb{R}$ the angle of attack in radians.
Let $Z : [0, c] \to \mathbb{R}$ be the mean camber line, continuously differentiable on $[0, c]$, with
$Z(0) = Z(c) = 0$, so that both ends of the camber line lie on the chord, the segment $[0, c]$ of the $x$-axis from
which $\alpha$ is measured; the leading edge is at $x = 0$ and the trailing edge at $x = c$. A function
$\gamma : (0, c) \to \mathbb{R}$, the strength of the vortex sheet with clockwise circulation counted positive,
**solves the thin-airfoil problem** for $(c, U, \alpha, Z)$ when the following three conditions hold.

1. $\gamma$ is Lebesgue integrable on $(0, c)$.
2. **Thin-airfoil equation.** At every $x \in (0, c)$,

    $$
    \frac{1}{2\pi}\,\mathrm{p.v.}\!\int_0^c \frac{\gamma(\xi)}{x - \xi}\,d\xi = U\bigl(\alpha - Z'(x)\bigr).
    $$

    Here the Cauchy principal value cuts out an interval symmetric about $x$: for every $\varepsilon$ with
    $0 < \varepsilon < \min(x, c - x)$ the integrals of $\gamma(\xi)/(x - \xi)$ over $(0, x - \varepsilon)$ and over
    $(x + \varepsilon, c)$ exist, and their sum has a limit as $\varepsilon \to 0^+$, which is the left side times
    $2\pi$.
3. **Kutta condition.** $\gamma(x) \to 0$ as $x \to c^-$.

The **circulation** of the sheet is $\Gamma = \int_0^c \gamma(\xi)\,d\xi$, counted positive clockwise.

The continuous differentiability of $Z$ and condition 1 are regularity conventions of this page, not part of the
cited formulation, which states no regularity class: they restrict the lecture notes' problem to a class in which
the slope $Z'$, the principal value and the circulation are defined.

## Context

The model is the two-dimensional flow of an incompressible, inviscid fluid past a thin airfoil section, linearized
in the angle of attack and the camber (NACA Report 833, p. 18; Lecture 2 notes, p. 1). The left side of the
equation is minus the vertical velocity that the sheet induces at the point $x$ of the chord, and the right side
is, to first order, the free-stream velocity component normal to the camber line; the equation says that the total
velocity at $x$ is tangent to the camber line. The Kutta condition is the model's form of the requirement that the
flow leave a sharp trailing edge smoothly.

## Depends on

None.

## Proof depends on

None.

## Sources

- MIT OpenCourseWare, *16.01 Unified Engineering I, II, III & IV*, Fall 2005–Spring 2006, Fluids (16.03–16.04),
  [Lecture 2 notes](https://ocw.mit.edu/courses/16-01-unified-engineering-i-ii-iii-iv-fall-2005-spring-2006/8526c02c3425c38a434d5c77172c9a6d_f02_sp.pdf) (PDF of 24 July 2006):
  the single-vortex-sheet model and its approximations 1–4 (p. 1), the velocity induced by the sheet and the
  tangency equation (3) for $0 < x < c$ (p. 2), the trailing-edge Kutta condition $\gamma = 0$ (p. 3), and the
  circulation as the integral of $\gamma$ over the chord (p. 4).
- H. J. Allen, [*General theory of airfoil sections having arbitrary shape or pressure distribution*](https://ntrs.nasa.gov/citations/19930091910),
  NACA Report 833 (1945): the velocity induced on the chord, eq. (1), p. 1, the tangency condition, eq. (2), p. 2,
  and, p. 2, the Kutta condition for a sharp trailing edge, under which the flow leaves the edge smoothly and the
  vorticity there vanishes, in contrast with a strut whose rounded trailing edge carries no lift in inviscid theory;
  the assumptions of an incompressible, inviscid fluid and of small camber and camber slope, p. 18.
- F. W. J. Olver et al. (eds.), [*NIST Digital Library of Mathematical Functions*](https://dlmf.nist.gov/1.4#v),
  Release 1.2.9 of 2026-12-15, §1.4(v), eq. (1.4.24): the Cauchy principal value with symmetric cutoffs.

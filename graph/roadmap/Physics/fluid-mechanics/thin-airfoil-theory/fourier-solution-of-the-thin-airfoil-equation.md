# Fourier-series solution of the thin-airfoil equation

Let $c > 0$, $U > 0$, $\alpha \in \mathbb{R}$ and the camber line $Z$ be as in the
[thin-airfoil boundary-value problem](thin-airfoil-boundary-problem.md), and describe the points of the chord by
$x = \tfrac c2 (1 - \cos\theta)$ with $\theta \in [0, \pi]$, so that $\theta = 0$ at the leading edge and
$\theta = \pi$ at the trailing edge. Suppose that the camber slope has a cosine expansion

$$
Z'\!\left(\tfrac c2 (1 - \cos\theta)\right) = B_0 + \sum_{n \ge 1} A_n \cos n\theta \qquad (0 \le \theta \le \pi)
$$

with real coefficients such that $\sum_{n \ge 1} n\,\lvert A_n\rvert < \infty$, and put $A_0 = \alpha - B_0$. Then

$$
A_0 = \alpha - \frac1\pi \int_0^\pi Z'\!\left(\tfrac c2 (1 - \cos\theta)\right) d\theta, \qquad
A_n = \frac2\pi \int_0^\pi Z'\!\left(\tfrac c2 (1 - \cos\theta)\right) \cos n\theta \, d\theta \quad (n \ge 1),
$$

and the function $\gamma$ on $(0, c)$ given at $x = \tfrac c2 (1 - \cos\theta)$, $0 < \theta < \pi$, by

$$
\gamma(x) = 2U\left(A_0\,\frac{1 + \cos\theta}{\sin\theta} + \sum_{n \ge 1} A_n \sin n\theta\right)
$$

solves the thin-airfoil problem for $(c, U, \alpha, Z)$: it is integrable on $(0, c)$, satisfies the
thin-airfoil equation at every point of $(0, c)$, and tends to $0$ at the trailing edge. Of the coefficients, only
$A_0$ depends on $\alpha$; the $A_n$ with $n \ge 1$ depend on the camber line alone.

## Depends on

- [Thin-airfoil boundary-value problem](thin-airfoil-boundary-problem.md)

## Proof depends on

- [Glauert's principal-value integral](glauert-principal-value-integral.md): in the variable $\theta$, the
  thin-airfoil equation at $x = \tfrac c2 (1 - \cos\theta_0)$ has the kernel
  $\sin\theta / (\cos\theta - \cos\theta_0)$. The leading term uses the integral with $n = 0$ and $n = 1$, since
  $(1 + \cos\theta)/\sin\theta$ times $\sin\theta$ is $1 + \cos\theta$; each term $\sin n\theta \sin\theta$ is
  $\tfrac12[\cos(n - 1)\theta - \cos(n + 1)\theta]$ and gives $-\pi \cos n\theta_0$. The bound
  $\sum n\lvert A_n\rvert < \infty$ makes the series and its derivative converge uniformly, which lets the
  principal value be taken term by term.
- [Change of variables in the Lebesgue integral on the line](../../../Analysis/real-functions/integration/change-of-variables-on-an-interval.md):
  the substitution $\xi = \tfrac c2 (1 - \cos\theta)$, $d\xi = \tfrac c2 \sin\theta\,d\theta$, which turns
  $1/(x - \xi)$ into $\tfrac 2c\,1/(\cos\theta - \cos\theta_0)$; near $\theta_0$ the cut-out interval in $\xi$
  corresponds to an interval about $\theta_0$ that is symmetric to first order, which leaves the principal
  value unchanged.

## Remarks

The source's claims beyond the statement above. The lecture notes cited below represent $\alpha - Z'$ by a
cosine series truncated after finitely many terms, say that a large enough number of terms brings it arbitrarily
close to any given slope, and that for a smooth slope the higher coefficients decrease quickly (Lecture 3 notes,
pp. 1–2). Allen writes the strength of a sheet that need not meet the Kutta condition with one more term,
$A_0'' \tan\tfrac\theta2$, which is unbounded at the trailing edge, and the Kutta condition sets $A_0'' = 0$
(NACA Report 833, eqs. (4) and (13), p. 2).

## Sources

- MIT OpenCourseWare, *16.01 Unified Engineering I, II, III & IV*, Fall 2005–Spring 2006, Fluids (16.03–16.04),
  [Lecture 3 notes](https://ocw.mit.edu/courses/16-01-unified-engineering-i-ii-iii-iv-fall-2005-spring-2006/62b032d7387bde66aae5d69be14acd8f_f03_sp.pdf) (PDF of 24 July 2006):
  the cosine series of $\alpha - Z'$ and its coefficients (pp. 1–2) and the sheet strength $\gamma(\theta)$
  solving the thin-airfoil equation (p. 2); the case $Z = 0$, with $\gamma = 2\alpha U (1 + \cos\theta)/\sin\theta$,
  is in the [Lecture 2 notes](https://ocw.mit.edu/courses/16-01-unified-engineering-i-ii-iii-iv-fall-2005-spring-2006/8526c02c3425c38a434d5c77172c9a6d_f02_sp.pdf) (PDF of 24 July 2006), p. 3.
- H. J. Allen, [*General theory of airfoil sections having arbitrary shape or pressure distribution*](https://ntrs.nasa.gov/citations/19930091910),
  NACA Report 833 (1945), pp. 1–2: the change of variable, eq. (3), the series for the vorticity, eq. (4), its
  substitution into the tangency condition with Glauert's integral, eqs. (5)–(8), and the coefficients under the
  Kutta condition, eq. (13).

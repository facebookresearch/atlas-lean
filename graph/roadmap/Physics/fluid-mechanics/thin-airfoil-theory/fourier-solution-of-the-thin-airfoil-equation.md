# Fourier-series solution of the thin-airfoil equation

Let $c > 0$, $U > 0$, $\alpha \in \mathbb{R}$ and the camber line $Z$ be as in the
[thin-airfoil boundary-value problem](thin-airfoil-boundary-problem.md), and describe the points of the chord by
$x = \tfrac c2 (1 - \cos\theta)$ with $\theta \in [0, \pi]$, so that $\theta = 0$ at the leading edge and
$\theta = \pi$ at the trailing edge. Suppose that, for some integer $N \ge 1$ and real numbers
$B_0, A_1, \dots, A_N$, the camber slope is the finite cosine sum

$$
Z'\!\left(\tfrac c2 (1 - \cos\theta)\right) = B_0 + \sum_{n=1}^{N} A_n \cos n\theta \qquad (0 \le \theta \le \pi),
$$

and put $A_0 = \alpha - B_0$. Then the function $\gamma$ on $(0, c)$ given at $x = \tfrac c2 (1 - \cos\theta)$,
$0 < \theta < \pi$, by

$$
\gamma(x) = 2U\left(A_0\,\frac{1 + \cos\theta}{\sin\theta} + \sum_{n=1}^{N} A_n \sin n\theta\right)
$$

solves the thin-airfoil problem for $(c, U, \alpha, Z)$: it is integrable on $(0, c)$, satisfies the
thin-airfoil equation at every point of $(0, c)$, and tends to $0$ at the trailing edge. Of the coefficients, only
$A_0$ depends on $\alpha$; $A_1, \dots, A_N$ depend on the camber line alone.

## Depends on

- [Thin-airfoil boundary-value problem](thin-airfoil-boundary-problem.md)
- [Principal-value integrals of Chebyshev polynomials (Glauert's integrals)](glauert-principal-value-integral.md):
  the proof uses both identities. Put $y = \cos\theta = 1 - 2\xi/c$ and $y_0 = 1 - 2x/c$. Since
  $(1 + \cos\theta)/\sin\theta = (T_0(y) + T_1(y))/\sqrt{1 - y^2}$ and $\sin n\theta = U_{n-1}(y)\sqrt{1 - y^2}$, the
  first identity with $n = 0$ and $n = 1$ turns the leading term into $U A_0$, and the second identity turns each
  term $n \ge 1$ into $-U A_n T_n(y_0) = -U A_n \cos n\theta_0$ at $x = \tfrac c2 (1 - \cos\theta_0)$; the sum is
  $U(\alpha - Z'(x))$.

## Proof depends on

- [Change of variables in the Lebesgue integral on the line](../../../Analysis/real-functions/integration/change-of-variables-on-an-interval.md):
  the substitution $\xi = \tfrac c2 (1 - y)$ is affine, so on each truncated interval it turns
  $\int \gamma(\xi)/(x - \xi)\,d\xi$ into $\int \gamma/(y - y_0)\,dy$ and the interval cut out symmetrically about
  $x$ into one cut out symmetrically about $y_0$. It also gives the integrability of $\gamma$, whose leading term
  is $2UA_0(1 + y)/\sqrt{1 - y^2}$ in the variable $y$.

## Remarks

The source's claims beyond the statement above. The lecture notes cited below obtain the coefficients from the
slope by the cosine integrals $A_0 = \alpha - \frac1\pi\int_0^\pi Z'\,d\theta$ and
$A_n = \frac2\pi\int_0^\pi Z' \cos n\theta\,d\theta$, with $Z'$ evaluated at $\tfrac c2 (1 - \cos\theta)$
(Lecture 3 notes, p. 2). Allen writes the strength of a sheet that need not meet the Kutta condition with one more
term, $2U A_0'' \tan\tfrac\theta2$, which diverges at the trailing edge when $A_0'' \ne 0$, and the Kutta condition
sets $A_0'' = 0$ (NACA Report 833, eqs. (4) and (13), p. 2).

## Sources

- MIT OpenCourseWare, *16.01 Unified Engineering I, II, III & IV*, Fall 2005–Spring 2006, Fluids (16.03–16.04),
  [Lecture 3 notes](https://ocw.mit.edu/courses/16-01-unified-engineering-i-ii-iii-iv-fall-2005-spring-2006/62b032d7387bde66aae5d69be14acd8f_f03_sp.pdf) (PDF of 24 July 2006):
  the finite cosine sum for $\alpha - Z'$ (p. 1), the sheet strength $\gamma(\theta)$ that solves the thin-airfoil
  equation for it and its coefficients, of which only $A_0$ depends on $\alpha$ (p. 2); the case $Z = 0$, with
  $\gamma = 2\alpha U (1 + \cos\theta)/\sin\theta$, its trailing-edge value $0$ and its integrable leading-edge
  singularity, is in the [Lecture 2 notes](https://ocw.mit.edu/courses/16-01-unified-engineering-i-ii-iii-iv-fall-2005-spring-2006/8526c02c3425c38a434d5c77172c9a6d_f02_sp.pdf) (PDF of 24 July 2006), pp. 3–4.
- H. J. Allen, [*General theory of airfoil sections having arbitrary shape or pressure distribution*](https://ntrs.nasa.gov/citations/19930091910),
  NACA Report 833 (1945), pp. 1–2: the change of variable, eq. (3), the series for the vorticity, eq. (4), its
  substitution into the tangency condition, eqs. (5)–(8), and the coefficients under the Kutta condition, eq. (13).

# Principal-value integrals of Chebyshev polynomials (Glauert's integrals)

Let $T_n$ and $U_n$ be the Chebyshev polynomials of the first and second kinds, so that, for every integer
$n \ge 0$ and every $\theta$ with $0 < \theta < \pi$, $T_n(\cos\theta) = \cos n\theta$ and
$U_n(\cos\theta) = \sin((n + 1)\theta)/\sin\theta$; separately, $U_{-1} = 0$ by convention. For every
$x \in (-1, 1)$,

$$
\mathrm{p.v.}\!\int_{-1}^{1} \frac{T_n(y)}{(y - x)\sqrt{1 - y^2}}\,dy = \pi\,U_{n-1}(x) \qquad (n \ge 0),
$$

$$
\mathrm{p.v.}\!\int_{-1}^{1} \frac{U_{n-1}(y)\sqrt{1 - y^2}}{y - x}\,dy = -\pi\,T_n(x) \qquad (n \ge 1).
$$

Each principal value is the limit as $\varepsilon \to 0^+$ of the sum of the integrals over $(-1, x - \varepsilon)$ and
$(x + \varepsilon, 1)$, which exist as Lebesgue integrals for $0 < \varepsilon < \min(1 + x, 1 - x)$; the statement
includes that the limits exist. In particular the first principal value is $0$ for $n = 0$ and $\pi$ for $n = 1$.

## Depends on

None.

## Proof depends on

- [Integral of a derivative on an ordered interval](../../../../Analysis/real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md):
  the case $n = 0$ of the first identity, from an explicit antiderivative of $1/((y - x)\sqrt{1 - y^2})$ on each
  side of $x$ whose values at $x \mp \varepsilon$ differ by $o(1)$. The case $n = 1$ follows by writing
  $y = (y - x) + x$, the higher cases by the recurrences $T_{n+1}(y) = 2yT_n(y) - T_{n-1}(y)$ and
  $U_n(y) = 2yU_{n-1}(y) - U_{n-2}(y)$, and the second identity from the first, since
  $(1 - y^2)\,U_{n-1}(y) = \tfrac12\bigl(T_{n-1}(y) - T_{n+1}(y)\bigr)$ and $U_n(y) - U_{n-2}(y) = 2T_n(y)$.
- [Change of variables in the Lebesgue integral on the line](../../../../Analysis/real-functions/integration/change-of-variables-on-an-interval.md):
  the substitution $y = \cos\theta$ on the truncated intervals, which gives the integrability there, and the
  weighted integrals $\int_{-1}^{1} T_n(y)(1 - y^2)^{-1/2}\,dy = \int_0^\pi \cos n\theta\,d\theta$, equal to $\pi$
  for $n = 0$ and to $0$ for $n \ge 1$, which the recurrence step uses.

## Remarks

The source's claims beyond the statement above. The DLMF derives both identities from the case
$\alpha = \beta = \pm\tfrac12$ of a theorem of Szegő on Jacobi polynomials (§18.17(viii), notes). Allen states the
first identity in the angle variable: his eq. (7), read as a principal value with the convention above, says that
for every integer $n \ge 0$ and $0 < \theta_0 < \pi$,
$\mathrm{p.v.}\int_0^\pi \cos n\theta / (\cos\theta - \cos\theta_0)\,d\theta = \pi\sin n\theta_0/\sin\theta_0$; he prints it
as an ordinary integral, uses it to solve the thin-airfoil equation (NACA Report 833, eq. (7), p. 2), gives no proof
and credits the formula to H. Glauert, *The Elements of Aerofoil and Airscrew Theory* (Cambridge University Press, 1926),
pp. 87–93 (not read; unverified).

## Sources

- F. W. J. Olver et al. (eds.), [*NIST Digital Library of Mathematical Functions*](https://dlmf.nist.gov/18.17#viii),
  Release 1.2.9 of 2026-12-15: eqs. (18.17.42) and (18.17.43), §18.17(viii), which it states as Cauchy principal
  values in the sense of §1.4(v), eq. (1.4.24); the trigonometric forms (18.5.1) and (18.5.2) of $T_n$ and $U_n$;
  the convention that the polynomial of index $-1$ is $0$, §18.2(iii).
- H. J. Allen, [*General theory of airfoil sections having arbitrary shape or pressure distribution*](https://ntrs.nasa.gov/citations/19930091910),
  NACA Report 833 (1945), eq. (7), p. 2.

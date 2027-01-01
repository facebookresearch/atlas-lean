# Covariance of occupation integrals under an initial law

Let $X$ be a regular diffusion on $[0,1]$ with first exit time $T^*$ from
$(0,1)$ and initial probability law $\lambda$ on $(0,1)$, as in the
[ordered occupation integral](ordered-occupation-integral-before-first-exit.md).
Write $A_f = \int_0^{T^*} f(X_t)\,dt$, $(Gf)(x) = E_x[A_f]$ and
$\lambda f = \int_{(0,1)} f\,d\lambda$ for nonnegative Borel $f$ on $(0,1)$,
using $0\cdot\infty=0$ in products of nonnegative functions.

For nonnegative Borel functions $g,h$ on $(0,1)$ satisfying
$\lambda G(g\,Gg)<\infty$ and $\lambda G(h\,Gh)<\infty$, the covariance under
this initial law is

$$
\operatorname{Cov}_\lambda(A_g,A_h)
= \lambda G(g\,Gh) + \lambda G(h\,Gg) - (\lambda Gg)(\lambda Gh).
$$

For $h=g$ the second moment is

$$
E_\lambda[A_g^2] = 2\lambda G(g\,Gg).
$$

## Depends on

- [An ordered occupation integral before first exit](ordered-occupation-integral-before-first-exit.md)

## Proof depends on

- [Kac's product moment formula before first exit](kac-product-moment-formula-before-first-exit.md)

## Sources

- P. J. Fitzsimmons and J. Pitman, *Kac’s moment formula and the Feynman–Kac formula for additive functionals of a Markov process*, Stochastic Processes and their Applications 79 (1999), §1, (1)–(5) and the paragraph after (6), pp. 117–119 (second moment and first exit from an interval); [§3.3, (22)–(24) and the finiteness condition following (24), p. 123](https://www.stat.berkeley.edu/~pitman/kac.pdf#page=7).

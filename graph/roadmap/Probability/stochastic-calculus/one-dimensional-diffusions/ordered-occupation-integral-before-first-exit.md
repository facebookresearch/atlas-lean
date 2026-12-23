# An ordered occupation integral before first exit

Let $X$ be a regular diffusion on $[0,1]$ as in the moment recursion, and let
$T^* = \inf\{t \ge 0 : X_t \notin (0,1)\}$, with $\inf\varnothing = \infty$.
Write $E_x$ for expectation starting at $x \in (0,1)$ and $E_\lambda$ for
expectation with initial probability law $\lambda$ on $(0,1)$. For a nonnegative
Borel function $f$ on $(0,1)$, write

$$
A_f = \int_0^{T^*} f(X_t)\,dt, \qquad (Gf)(x) = E_x[A_f], \qquad
\lambda f = \int_{(0,1)} f(x)\,\lambda(dx).
$$

For nonnegative Borel functions $g,h$ on $(0,1)$, the contribution with $g$
evaluated at the earlier time satisfies

$$
E_\lambda\!\left[\int_0^{T^*} g(X_s)\left(\int_s^{T^*} h(X_t)\,dt\right)ds\right]
= E_\lambda\!\left[\int_0^{T^*} g(X_s)(Gh)(X_s)\,ds\right]
= \lambda G(g\,Gh).
$$

The time integrals exclude the exit time. The equalities hold in $[0,\infty]$, with
$0\cdot\infty=0$.

## Depends on

- [Moment recursion for additive path functionals](kac-maruyama-kimura-moment-recursion.md)
- [Green function, occupation times and mean exit times of a one-dimensional diffusion](../../../Biology/population-genetics/diffusion-theory/selection-duality-and-general-one-dimensional-di/green-function-occupation-times-and-mean-exit-ti.md)

## Proof depends on

- [Tonelli's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md)

## Sources

- P. J. Fitzsimmons and J. Pitman, *Kac’s moment formula and the Feynman–Kac formula for additive functionals of a Markov process*, Stochastic Processes and their Applications 79 (1999), §1, (1)–(3) and the paragraph after (6), pp. 117–119 (Green operator and first exit from an interval); §2, (10)–(15), p. 121 (Markov property and occupation identity); [§3.3, (23), p. 123](https://www.stat.berkeley.edu/~pitman/kac.pdf#page=7).

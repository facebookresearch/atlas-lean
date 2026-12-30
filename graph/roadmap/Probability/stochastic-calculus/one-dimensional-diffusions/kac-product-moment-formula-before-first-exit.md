# Kac's product moment formula before first exit

Take a regular diffusion $X$ on $[0,1]$, its first exit time $T^*$ from $(0,1)$
and an initial probability law $\lambda$ on $(0,1)$, as in the
[ordered occupation integral](ordered-occupation-integral-before-first-exit.md).
For a nonnegative Borel function $v$ on $(0,1)$, let
$A_v = \int_0^{T^*} v(X_t)\,dt$. Write $(Gf)(x)=E_x[A_f]$ for the Green operator,
$G_v f = G(vf)$ and $\lambda f = \int_{(0,1)} f\,d\lambda$.

Let $n\ge 1$ be an integer and let $v_1,\ldots,v_n$ be nonnegative Borel
functions on $(0,1)$. Then

$$
E_\lambda\!\left[\prod_{i=1}^n A_{v_i}\right]
= \sum_{\pi\in S_n} \lambda G_{v_{\pi(1)}} \cdots G_{v_{\pi(n)}}\mathbf 1.
$$

Here $\mathbf 1$ is the constant function one, the operators act from right to
left, and $S_n$ permutes the indices $1,\ldots,n$, even when some functions
coincide. Both sides take values in $[0,\infty]$, with $0\cdot\infty=0$.

## Depends on

- [An ordered occupation integral before first exit](ordered-occupation-integral-before-first-exit.md)

## Proof depends on

- [Finite-dimensional kernel of a Markov semigroup at ordered times](../../markov-chains/markov-processes-from-transition-semigroups/finite-chain-kernel.md)
- [Tonelli's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md)

## Sources

- P. J. Fitzsimmons and J. Pitman, *Kac’s moment formula and the Feynman–Kac formula for additive functionals of a Markov process*, Stochastic Processes and their Applications 79 (1999), §1, (1)–(4) and the paragraph after (6), pp. 117–119 (first exit from an interval and weighted Green operators); §3.1, (20), p. 122 (time integrals); [§3.6, (27), p. 124](https://www.stat.berkeley.edu/~pitman/kac.pdf#page=8).

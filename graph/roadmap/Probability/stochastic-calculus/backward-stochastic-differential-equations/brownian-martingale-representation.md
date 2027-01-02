# Brownian martingale representation theorem

Let $T > 0$, let $\Omega = C([0, T])$ be the space of continuous real paths on $[0, T]$ with the Wiener measure $P$, let $B_t(\omega) = \omega(t)$ be the coordinate process, a Brownian motion under $P$, and let $\mathcal{F}_t = \sigma(B_s : s \le t)$ for $0 \le t \le T$. Write $\int_0^t f \, dB$ for the [Itô integral](../it-integral/ito-integral-2.md) of a progressively measurable process $f$ on $[0, T] \times \Omega$ with $E \int_0^T f_s^2 \, ds < \infty$.

**Theorem.**

1. The linear span of the random variables

    $$
    \exp\Bigl( \int_0^T h(s) \, dB_s - \frac{1}{2} \int_0^T h(s)^2 \, ds \Bigr), \qquad h \in L^2([0, T]) \text{ deterministic},
    $$

    is dense in $L^2(\Omega, \mathcal{F}_T, P)$.

2. For every $F \in L^2(\Omega, \mathcal{F}_T, P)$ there is a progressively measurable process $f$ on $[0, T] \times \Omega$ with $E \int_0^T f_s^2 \, ds < \infty$ such that

    $$
    F = E[F] + \int_0^T f_s \, dB_s \quad \text{almost surely},
    $$

    and $f$ is unique up to $ds \otimes dP$-null sets.

3. For every square-integrable $(\mathcal{F}_t)$-martingale $(M_t)_{0 \le t \le T}$ there is a progressively measurable process $\sigma$ on $[0, T] \times \Omega$ with $E \int_0^T \sigma_s^2 \, ds < \infty$ such that, for every $t \in [0, T]$,

    $$
    M_t = M_0 + \int_0^t \sigma_s \, dB_s \quad \text{almost surely}.
    $$

## Depends on

- [Existence of Brownian motion](../construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/exists-is-brownian-real.md): the Wiener measure $P$, the law of a Brownian motion on $[0, T]$.
- [Itô integral process](../it-integral/ito-integral-2.md): the stochastic integrals $\int_0^t f \, dB$.

## Proof depends on

- [Exponential martingale for bounded integrands](../it-s-formula/exponential-martingale-for-bounded-integrands.md): for a bounded deterministic $h$, the exponential $Z_T$ in part 1 equals $1 + \int_0^T Z_s h(s) \, dB_s$ (existence in part 2); the proof of part 1 uses only step functions $h$, so these exponentials are already dense.
- [Itô isometry for progressive integrands](../it-integral/lintegral-ito-integral-sq-of-is-progress.md): uniqueness in part 2, and passing to $L^2$ limits in the existence proof.
- [Martingale property for progressive integrands](../it-integral/martingale-ito-integral-of-is-progressiv.md): consistency of the integrands obtained for different times in part 3.
- [Density of smooth cylinder functionals of Brownian motion](brownian-cylinder-functionals-dense.md): a variable orthogonal to the exponentials of part 1 is orthogonal to every $\varphi(B_{t_1}, \ldots, B_{t_n})$, hence zero (part 1).

## Sources

- J. Quastel, *Stochastic Calculus*, Lecture 11, lecture slides, University of Toronto, dated 30 March 2007, <https://www.math.toronto.edu/quastel/Stochastic/Lecture11.pdf>: slide 1 (statement of part 3), slides 2 and 3 (the density lemma, part 1), slides 4 to 6 (part 2 with its uniqueness and existence proofs) and slide 7 (proof of part 3).

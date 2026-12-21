# Compensated-generator martingale of a finite chain

Let $Q$ be a [rate matrix](../rate-matrices-of-finite-continuous-time-markov-c/is-rate-matrix.md) on a finite nonempty state set $S$, and let $(X_t)_{t\ge 0}$ be its canonical [path process](ctmc-path.md) under an arbitrary initial probability law $\mu$. For $f:S\to\mathbb R$, write $(Qf)(x)=\sum_{y\in S}Q(x,y)f(y)$. Then

$$M_t=f(X_t)-f(X_0)-\int_0^t (Qf)(X_u)\,du$$

is an integrable real martingale for the natural filtration $\mathcal F_t=\sigma(X_u:0\le u\le t)$: it is adapted and $\mathbb E_\mu[M_t\mid\mathcal F_s]=M_s$ almost surely for every pair of real times $0\le s\le t$. This is the martingale identity for $Q$ with every real function on the finite state set as a test function.

Both $f$ and $Qf$ are bounded. The path is jointly measurable. To see that the integral up to time $t$ is measurable for $\mathcal F_t$, approximate each $u\in[0,t]$ by the first point at or after $u$ of a uniform grid of $[0,t]$. Every grid coordinate is $\mathcal F_t$-measurable, and the right-continuity of the path gives the limit, with the fixed state used at and after any explosion. Thus $M_t$ is integrable and adapted. For $0\le s\le t$, the [conditional transition formula](conditional-expectation-of-finite-ctmc-state-function.md) applies both to $f$ and to $Qf$. Testing against every event in $\mathcal F_s$ and using Fubini for the bounded integrand gives

$$\mathbb E_\mu\left[\int_s^t(Qf)(X_u)\,du\;\middle|\;\mathcal F_s\right]=\int_s^t (P_{u-s}Qf)(X_s)\,du.$$

Here $P_v=e^{vQ}$ commutes with $Q$. The [backward equation](../the-transition-semigroup-of-a-finite-continuous/has-deriv-at-ctmc-transition-backward.md) gives $P_{t-s}f-f=\int_s^t P_{u-s}Qf\,du$. Substituting this identity shows that $\mathbb E_\mu[M_t-M_s\mid\mathcal F_s]=0$ almost surely.

In particular, if $Qf=0$, then $f(X_t)$ is a martingale. For a birth–death chain on $\{0,\ldots,N\}$ with $N\ge 1$, equal upward and downward rates at each interior state, and absorbing endpoints, $f(i)=i/N$ satisfies $Qf=0$: the two interior increments cancel, and the endpoint rows are zero. This gives a bounded martingale for any common clock scale, including the neutral Moran count chain.

## Depends on

- [Rate matrix](../rate-matrices-of-finite-continuous-time-markov-c/is-rate-matrix.md)
- [Canonical finite-chain path](ctmc-path.md)
- [Natural filtration of a process](../../../stochastic-calculus/markov-properties-and-paths-of-brownian-motion/blumenthal-zero-one-law/natural-filtration.md)
- [Conditional expectation](../../../foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)

## Proof depends on

- [Conditional expectation of a finite-chain state function](conditional-expectation-of-finite-ctmc-state-function.md)
- [Joint measurability of the path](measurable-ctmc-path-uncurry.md) and [non-explosion](ae-tendsto-ctmc-jump-time.md)
- [Kolmogorov backward equation](../the-transition-semigroup-of-a-finite-continuous/has-deriv-at-ctmc-transition-backward.md) and [commutation with the transition matrix](../the-transition-semigroup-of-a-finite-continuous/commute-ctmc-transition.md)
- [Fubini's theorem](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)
- [Uniqueness of the conditional expectation](../../../foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/ae-eq-cond-exp-of-forall-set-integral-eq.md)

## Informally uses

- [Discrete-time martingales](../../../martingales/martingales-submartingales-and-supermartingales/martingale.md) give the corresponding notion for integer times.

## Sources

- S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley, 1986, Chapter 4, §1, Proposition 1.7, p. 162 (the generator martingale for a progressive Markov process).
- T. G. Kurtz, [*Generators, martingale problems, and stochastic equations*](https://mathweb.ucsd.edu/~williams/seminars/stoch/kurtzlecture1a19.pdf), slides 2–3 (the semigroup and conditional-expectation calculation).

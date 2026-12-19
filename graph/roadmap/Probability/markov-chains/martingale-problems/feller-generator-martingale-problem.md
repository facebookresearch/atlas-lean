# Feller processes solve the martingale problem of their generator

Let $E$ be a compact metric space and $(T_t)_{t\ge 0}$ a Feller semigroup on $C(E)$, the real continuous functions with the supremum norm. Thus $(T_t)$ is a strongly continuous semigroup of positive contractions with $T_t1=1$. Its generator $A$ has domain $\mathcal D(A)$ consisting of those $f\in C(E)$ for which $(T_hf-f)/h$ converges in the supremum norm as $h\downarrow 0$; $Af$ is this limit.

Let $X$ be an $E$-valued adapted process with càdlàg paths on a filtered probability space $(\Omega,\mathcal F,(\mathcal F_t),\mathbb P)$, and let $\mu$ be the law of $X_0$. Suppose $X$ is Markov with semigroup $(T_t)$ relative to $(\mathcal F_t)$: for every $h\in C(E)$ and $t,s\ge 0$,

$$\mathbb E[h(X_{t+s})\mid\mathcal F_t]=(T_sh)(X_t)\qquad\text{almost surely}.$$

Then $X$ solves the $(A,\mu)$ martingale problem with respect to $(\mathcal F_t)$. That is, for every $f\in\mathcal D(A)$ the process

$$M_t^f=f(X_t)-f(X_0)-\int_0^t(Af)(X_r)\,dr,\qquad t\ge 0,$$

is an $(\mathcal F_t)$-martingale. The theorem allows jumps; it does not require continuous paths.

The time integral is adapted by progressive measurability, and $|M_t^f|\le 2\lVert f\rVert_\infty+t\lVert Af\rVert_\infty$. To check its increments, the Markov property gives $(T_sf)(X_t)-f(X_t)$ as the conditional mean of $f(X_{t+s})-f(X_t)$. Evaluate the [semigroup integral identity](../../../Analysis/operator-theory/integral-identities-for-semigroup-generators.md) at $X_t$: the result is $\int_0^s (T_u Af)(X_t)\,du$. By the [conditional expectation of the generator integral](conditional-expectation-of-the-generator-integral.md), this is also the conditional mean of the drift over $[t,t+s]$. The two terms cancel.

## Depends on

- [Martingale problems](martingale-problems-generic-definition.md)
- [Strongly continuous semigroups and their generators](../../../Analysis/operator-theory/strongly-continuous-contraction-semigroups.md)
- [Conditional expectation given a σ-field](../../foundations/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)

## Proof depends on

- [Progressive measurability of observables of an adapted càdlàg process](progressive-measurability-of-cadlag-observables.md)
- [The time integral of a progressive process is adapted](../../stochastic-calculus/ordinary-integrals-of-progressive-processes/adapted-time-integral.md)
- [Integral identities for a strongly continuous semigroup and its generator](../../../Analysis/operator-theory/integral-identities-for-semigroup-generators.md)
- [Conditional expectation of the generator integral for a Feller process](conditional-expectation-of-the-generator-integral.md)

## Sources

- T. G. Kurtz, [*Generators, martingale problems, and stochastic equations*](https://mathweb.ucsd.edu/~williams/seminars/stoch/kurtzlecture1a19.pdf), UC San Diego, January 17, 2019, slides 2–4. The Markov property, the conditional drift identity and the martingale conclusion all use the same given filtration.
- O. Kallenberg, *Foundations of Modern Probability*, 1st ed., Springer (1997), Lemma 7.1 (the conditional law of the future for a process Markov with respect to a given filtration) and Lemma 17.21 (Dynkin's formula for the canonical Feller process).
- S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley (1986), Chapter 4, Proposition 1.7 (the natural-filtration generator martingale) and §3 (the martingale problem with a specified filtration and initial law), <https://doi.org/10.1002/9780470316658>.

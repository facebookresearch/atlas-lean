# Markov chains on a finite set with converging generators converge in Skorokhod space

Let $E$ be a finite set with the discrete metric. For $N \ge 1$ let $P_N$ be a stochastic matrix on $E$, let $\varepsilon_N > 0$ with $\varepsilon_N \to 0$, and suppose that

$$
\frac{P_N - I}{\varepsilon_N} \to Q \qquad \text{entrywise} .
$$

Then $Q$ is a [rate matrix](../../markov-chains/finite-continuous-time-markov-chains/rate-matrices-of-finite-continuous-time-markov-c/is-rate-matrix.md). Let $(Y^N_g)_{g \ge 0}$ be a Markov chain with the transition matrix $P_N$, let $X^N_t = Y^N_{\lfloor t / \varepsilon_N \rfloor}$ for $t \ge 0$, and suppose that the law of $Y^N_0$ converges to a probability measure $\mu$ on $E$. Then $X^N$ converges in law in $D([0, \infty), E)$ with the local $J_1$ topology to the continuous-time Markov chain with the rate matrix $Q$ and the initial law $\mu$.

The hypothesis excludes in the limit two jumps at the same time: a chain that moves by two steps in consecutive generations with a probability of the order $\varepsilon_N$ does not satisfy it.

## Depends on

- [Rate matrix](../../markov-chains/finite-continuous-time-markov-chains/rate-matrices-of-finite-continuous-time-markov-c/is-rate-matrix.md)
- [Transition semigroup of a continuous-time Markov chain](../../markov-chains/finite-continuous-time-markov-chains/the-transition-semigroup-of-a-finite-continuous/ctmc-transition.md)
- [Path of a continuous-time Markov chain](../../markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-path.md)
- [Skorokhod space D([0,T],E) for a metric space E: J1 topology and embeddings](skorokhod-space-d-0-t-e-for-a-metric-space-e-j1.md)

## Proof depends on

- [Compound-interest limit for the exponential in a Banach algebra](../../../Analysis/operator-algebras/banach-algebras-and-functional-calculus/exponential-limits-and-the-lie-trotter-formula/tendsto-one-add-smul-pow.md)
- [Finite-dimensional distributions of a Markov chain](../../markov-chains/finite-dimensional-distributions-of-markov-chain/markov-chain-finite-dimensional-distribu.md)
- [Finite-dimensional distributions](../../markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-input-measure-real-ctmc-path-fdd.md)
- [Endpoint-aware modulus w'_T of finite-valued cadlag paths](endpoint-aware-modulus-w-t-of-finite-valued-cadl.md)
- [J1 tightness criterion for finite-state pure-jump processes (jump separation)](j1-tightness-criterion-for-finite-state-pure-jum.md)

## Expansion

A good expansion obtains the finite-dimensional distributions from powers of $P_N$, and bounds the probability of two jumps at a distance of at most $\delta$. First compare the statement with the convergence theorems for Markov chains in S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence* (not read; unverified).

## Sources

The proof given with this page is derived here. The statement is an instance of known convergence theorems; see the work named under Expansion.

# Law of a finite Markov chain at a fixed time

Let $\mu$ be a probability measure and let
$X$ be a Markov chain under $\mu$ with transition matrix $P$ on the states $\{0, \dots, M\}$
(`IsFiniteMarkovChain X P ℱ μ`) that starts at the state $i$ almost surely. Then for every time
$t$ and state $j$, $\mu(X_t = j) = P^t(i, j)$, the entry of the $t$-th power of $P$
(`StochasticMatrix.matPow`).

## Sources

- derived here, by induction on $t$ from the one-step law `IsFiniteMarkovChain.map_succ_eq_bind`.

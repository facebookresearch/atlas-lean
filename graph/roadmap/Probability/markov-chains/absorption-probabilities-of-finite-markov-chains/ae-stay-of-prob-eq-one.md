# A finite Markov chain stays at an absorbing state

Let $\mu$ be a probability measure, let
$X$ be a Markov chain under $\mu$ with transition matrix $P$ on the states $\{0, \dots, M\}$
(`IsFiniteMarkovChain X P ℱ μ`) and let $a$ be an absorbing state, $P(a, a) = 1$. Then for every
time $t$, almost surely, $X_t = a$ implies $X_{t+1} = a$.

## Sources

- derived here, from the Markov property `IsFiniteMarkovChain.markov_prop` integrated over the event $\{X_t = a\}$.

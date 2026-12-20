# Conditional expectation from the whole past of a finite continuous-time chain

Let $Q$
be a rate matrix on a finite nonempty state space $S$, and let $X$ be its canonical path with
any initial distribution. Write $P_u=e^{uQ}$, acting on real state functions $f$ by
$(P_u f)(i)=\sum_{j\in S}P_u(i,j)f(j)$. For $0\le s\le t$, with
$\mathcal F_s=\sigma(X_v:0\le v\le s)$, we have
$E[f(X_t)\mid\mathcal F_s]=(P_{t-s}f)(X_s)$ almost surely.

## Sources

- T. J. Sargent and J. Stachurski, *Continuous Time Markov Chains*, [Chapter 3, equation (3.8)](https://continuous-time-mcs.quantecon.org/markov_prop.html#equation-markovprop), for the conditional probability of each state given the entire history. The state-function form here is for an arbitrary real function rather than a single state.
- R. Durrett, *Essentials of Stochastic Processes*, second-edition manuscript, [§4.1, p. 119, and §4.2, (4.7)–(4.8), pp. 124–125](https://services.math.duke.edu/~rtd/EOSP/EOSP2E.pdf#page=123), for the finite-history Markov property and the transition matrix exponential.

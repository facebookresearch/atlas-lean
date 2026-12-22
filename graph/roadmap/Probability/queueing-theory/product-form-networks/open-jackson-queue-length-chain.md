# Queue-length chain of an open Jackson network

In an open Jackson network with single servers, let $n_i$ count the customers at station $i$, including any customer in service. From each initial queue-length vector, the process of queue-length vectors is an irreducible, non-explosive continuous-time Markov chain on $S=\mathbb Z_{\ge 0}^N$. Write $e_i$ for the $i$th coordinate vector. For every $n\in S$, its generator $Q=(q(n,m))_{n,m\in S}$ has the following off-diagonal rates:

- $q(n,n+e_i)=\lambda_i$ for $1\le i\le N$;
- $q(n,n-e_i)=\mu_i p_{i0}$ for $1\le i\le N$ with $n_i>0$;
- $q(n,n-e_i+e_j)=\mu_i p_{ij}$ for $1\le i,j\le N$ with $i\ne j$ and $n_i>0$.

All other off-diagonal rates are zero. A completion that sends a customer back to the same station leaves $n$ unchanged and is not an off-diagonal transition. The diagonal is $q(n,n)=-\sum_{m\ne n}q(n,m)$.

## Depends on

- [Open Jackson network with single servers](open-jackson-network.md)
- [Minimal continuous-time Markov chain on a countable state space](../../markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/jump-and-holding-time-construction-for-minimal-ctmcs.md): the conservative generator convention and the chain it determines when non-explosive.

## Proof depends on

- [Exponential interarrival times of a Poisson process](../../point-processes/poisson-processes/has-law-interarrival.md)
- [The memoryless property characterizes the exponential law](../../distributions/continuous/exponential-laws-hypoexponential-sums-competing-clocks/exponential-distribution/memoryless-property-characterizes-the-exponential-law.md)
- [Competing exponential clocks](../../distributions/continuous/exponential-laws-hypoexponential-sums-competing-clocks/exponential-distribution/competing-exponential-clocks.md)
- [Non-explosion criteria and Kolmogorov equations on a countable state space](../../markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/non-explosion-criteria-and-kolmogorov-equations.md): use the bounded-rate criterion for the sum of the displayed exit rates.

## Expansion

Link the identification of the queueing process with the jump-and-holding-time construction, including conditioning on the current state at service completions and arrivals. Record the uniform exit-rate bound and the queue-length reachability argument from the open routing condition.

## Sources

- H. Daduna, [*Stochastic Networks with Product Form Equilibrium*](https://doi.org/10.1016/S0169-7161(01)19013-9), *Handbook of Statistics* 19 (2001), Definition 2.5 and Theorem 2.6, pp. 313–314: the generator, conservativity, irreducibility and non-explosion with one server per station, including routing back to the same station.

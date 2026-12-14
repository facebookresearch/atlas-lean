# The Pigou bound bounds the price of anarchy of nonatomic routing

Let $\mathcal C$ be a class of nonnegative, continuous and nondecreasing latency functions on $[0, \infty)$, with [Pigou bound](pigou-bound-of-a-class-of-latency-functions.md) $\alpha(\mathcal C) \in [0, \infty]$. Consider a nonatomic routing instance, with finitely many edges, paths and commodities, in which the latency function of every edge agrees on $[0, \infty)$ with a member of $\mathcal C$. Then every [Wardrop flow](../is-wardrop.md) $f$ and every flow $f^*$ feasible for the same demand satisfy

$$
C(f) \le \alpha(\mathcal C)\, C(f^*)
$$

in $[0, \infty]$, where $C$ is the cost $\sum_e \ell_e(f_e)\, f_e$ and $\infty \cdot 0 = 0$.

## Sources

- Tim Roughgarden, "The Price of Anarchy is Independent of the Network Topology", Journal of Computer and System Sciences, 2003.
- Jose R. Correa, Andreas S. Schulz and Nicolas E. Stier-Moses, "Selfish Routing in Capacitated Networks", Mathematics of Operations Research, 2004.
- Tim Roughgarden, "CS364A: Algorithmic Game Theory, Lecture Notes", Stanford University, Fall 2013, 2013, Lecture 11, Theorem 3.3 (p. 6) and its proof (Section 5, pp. 8–9). The source states the bound for networks with one source and one sink, as $C(f)/C(f^*) \le \alpha(\mathcal C)$ for an equilibrium flow $f$ and an optimal flow $f^*$; the version for several commodities and every feasible $f^*$, in $[0, \infty]$, is derived here.

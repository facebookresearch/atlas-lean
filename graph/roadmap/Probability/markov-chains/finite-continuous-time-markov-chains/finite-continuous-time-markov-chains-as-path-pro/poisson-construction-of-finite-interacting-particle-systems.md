# Poisson construction of finite interacting particle systems

Let $\Lambda$ be a finite set of sites and $S$ a finite nonempty set of local states. Write $\eta^{x,s}$ for the configuration obtained from $\eta\in S^\Lambda$ by replacing its value at $x$ by $s$. For $s\ne\eta(x)$ let $c_x(\eta,s)\ge0$. Define the [rate matrix](../rate-matrices-of-finite-continuous-time-markov-c/is-rate-matrix.md) $Q$ by

$$Q(\eta,\eta^{x,s})=c_x(\eta,s)\quad(s\ne\eta(x)),$$

with all other off-diagonal entries zero and each row summing to zero. The [finite-chain path](ctmc-path.md) for $Q$ is unique in law for each initial distribution and has the following construction.

Choose $\bar c>0$ with $\sum_{s\ne\eta(x)}c_x(\eta,s)\le\bar c$ for every $x,\eta$. Run one independent [Poisson clock](../../../point-processes/poisson-processes/is-poisson-process.md) of rate $\bar c$ per site, with independent uniform marks on $[0,1]$, all independent of the initial configuration. At a ring of site $x$, use the state just before the ring to partition an initial segment of $[0,1)$ into disjoint half-open intervals of lengths $c_x(\eta,s)/\bar c$ in a fixed order on $S$. A mark in the interval for $s$ updates the value at $x$ to $s$; all other marks leave the state unchanged. Almost surely the resulting path is right-continuous with left limits and has the canonical finite-chain law. If all update rates are zero, including when there are no sites, the path is constant.

## Proof

A single-site change to a different value identifies both the changed site and the new value, so the off-diagonal entries are well defined. The clocks have finitely many rings on every bounded interval almost surely. There are no simultaneous rings almost surely: each clock has simple points, and, conditional on one clock, an independent clock has probability zero of ringing at any of its countably many times. Thus the updates define a path by chronological composition. Independent stationary increments of the clocks and independence of the marks show that the conditional law of future updates, given the past at a deterministic time, depends just on the current state.

Put $R=|\Lambda|\bar c$. In an interval of length $h$, there is exactly one ring, at a given site $x$, with probability $\bar c h e^{-Rh}$, while the probability of two or more rings is $O(h^2)$ by superposition. With just one ring the relevant mark interval has its specified length for the starting state. Consequently the transition matrix satisfies $P_h=I+hQ+O(h^2)$ entrywise; the diagonal follows from the row sums. The semigroup identity gives $P'_t=P_tQ$ with $P_0=I$, hence $P_t=e^{tQ}$. These are the canonical transition matrices; the same initial law and finite-dimensional distributions give the same path law on the coordinate σ-field.

## Depends on

- [Rate matrix](../rate-matrices-of-finite-continuous-time-markov-c/is-rate-matrix.md)
- [Path of a continuous-time Markov chain](ctmc-path.md)
- [Poisson process](../../../point-processes/poisson-processes/is-poisson-process.md)

## Proof depends on

- [Superposition of independent Poisson processes](../../../point-processes/poisson-processes/add.md)
- [The finite transition semigroup](../the-transition-semigroup-of-a-finite-continuous/ctmc-transition.md)
- [Finite-dimensional distributions of the constructed chain](ctmc-input-measure-real-ctmc-path-fdd.md)

## Sources

- J. M. Swart, [*A Course in Interacting Particle Systems*](https://arxiv.org/abs/1703.10007v1), §2.3, Proposition 2.5 (Poisson maps on a finite state space and their generator). The site clocks with marks give the finite specialization above.
- T. M. Liggett, *Interacting Particle Systems*, Springer, 1985 (graphical construction).

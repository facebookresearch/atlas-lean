# Expected transition counts up to a first hit in a finite CTMC

Let $X$ be a finite-state [continuous-time Markov chain](../finite-continuous-time-markov-chains-as-path-pro/ctmc-path.md) with rate matrix $Q$, started at $k$. Let $\tau=H_A$ be the [first hitting time](ctmc-hitting-time.md) of a subset $A$, with $\mathbb E_k\tau<\infty$. For distinct states $i,j$, let $N_{ij}(\tau)$ count actual jumps from $i$ to $j$ at positive times at most $\tau$; the jump that first enters $A$ is included. Then

$$\mathbb E_k N_{ij}(\tau)=Q_{ij}\,\mathbb E_k\int_0^\tau\mathbf 1_{\{X_s=i\}}\,ds.$$

Both sides are finite and both vanish if $i\in A$ or if $q_i=-Q_{ii}=0$. Summing over destinations gives the expected total number of actual jumps out of $i$ as $q_i$ times the expected occupation time. For two states $0,1$ with $A=\{1\}$, starting at $0$ with $Q_{01}>0$, there is exactly one such jump into $1$, and the mean occupation of $0$ before the hit is $1/Q_{01}$.

## Depends on

- [Path of a continuous-time Markov chain](../finite-continuous-time-markov-chains-as-path-pro/ctmc-path.md)
- [Hitting time of a continuous-time Markov chain](ctmc-hitting-time.md)

## Proof depends on

- [Expected occupation time from pre-hit visit counts](ctmc-prehit-occupation-from-visit-counts.md)
- [Jump matrix of a rate matrix](../finite-continuous-time-markov-chains-as-path-pro/ctmc-jump-matrix.md)
- [Jump-and-holding-time construction of a minimal CTMC](../finite-continuous-time-markov-chains-as-path-pro/jump-and-holding-time-construction-for-minimal-ctmcs.md)

## Proof

If $i\in A$, a departure from $i$ cannot occur by the first hit, including when $\tau=0$. If $q_i=0$, the state has no outgoing jump and every $Q_{ij}$ with $j\ne i$ is zero. In each case the formula follows without a division by $q_i$; the occupation expectation is always finite by the finite mean assumption.

Otherwise, use the pre-hit visits to $i$ with arrival time $J_n<\tau$ as in the occupation lemma. Each such positive-rate visit ends in an actual jump at $J_{n+1}\leq\tau$. It contributes one to $N_{ij}(\tau)$ precisely when the next state is $j$. The pre-hit visit event is determined by the arrival history; conditional on that history on a visit to $i$, the next destination has probability $Q_{ij}/q_i$. Therefore its expected marked contribution is $Q_{ij}/q_i$ times the probability of that visit. Tonelli sums over all visits. The result is $(Q_{ij}/q_i)\mathbb E_k V_i$, with no conditioning on the eventual total $V_i$. The occupation lemma turns this into the displayed identity; the sum over destinations uses $\sum_{j\ne i}Q_{ij}=q_i$. In the two-state case the first holding interval ends at the hit and has exponential rate $Q_{01}$, giving the example.

## Related topics

- [Backward equations for the mean hitting time](ctmc-hitting-time-backward.md)

## Sources

- J. R. Norris, [*Markov Chains*](https://www.statslab.cam.ac.uk/~jrn10/Markov/), Cambridge University Press (1997), Chapter 2, for the continuous-time chain framework. The count identity is derived above.

- R. Feres, [*Notes for Math 450: Continuoustime Markov chains and Stochastic Simulation*](https://www.math.wustl.edu/~feres/Math450Lect05.pdf), §§3–5, pp. 4–7, for the jump matrix and conditional next-state law. The formula follows by summing marked departures and applying the occupation lemma.

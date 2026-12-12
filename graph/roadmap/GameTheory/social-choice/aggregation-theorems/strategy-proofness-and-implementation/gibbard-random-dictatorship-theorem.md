# Gibbard's Random Dictatorship Theorem

The only strategy-proof and ex post efficient ways to choose an alternative at random from strict rankings draw a voter by a fixed lottery and implement that voter's favorite alternative.

## Statement

Let $A$ be a finite set of alternatives with $\lvert A\rvert\ge 3$, let $N=\{1,\dots,n\}$ with $n\ge 1$, and let $d\colon\mathcal{L}(A)^N\to\Delta(A)$ be a decision scheme on strict preference profiles. Then $d$ is strategy-proof in the stochastic dominance sense and ex post efficient if and only if it is a random dictatorship: there are weights $\lambda_1,\dots,\lambda_n\ge 0$ with $\sum_i\lambda_i=1$ such that, for every profile $P$ and every $a\in A$,

$$d(P)(a)=\sum_{i\in N:\ t(P_i)=a}\lambda_i,$$

where $t(P_i)$ denotes the top alternative of $P_i$.

Equivalently, the only non-manipulable ways to mix voting with chance that never select a unanimously dominated alternative draw an agent at random according to fixed probabilities and implement that agent's favorite alternative. When some $\lambda_i$ equals $1$ the scheme is deterministic, matching the dictatorship conclusion of the Gibbard–Satterthwaite theorem for onto rules.

## Expansion

1. Check that every random dictatorship is strategy-proof and ex post efficient: each dictator component puts all mass on the reporter's top alternative, which is never unanimously dominated, and an agent's report affects only the mass $\lambda_i$, which truthful reporting places on that agent's best alternative.
2. Show that stochastic dominance strategy-proofness implies *localization* (a change in one agent's preference that only swaps two adjacent alternatives moves probability only between those two alternatives) and *monotonicity* (the alternative moved up does not lose probability).
3. Prove Gibbard's decomposition: with $\lvert A\rvert\ge 3$, every strategy-proof decision scheme is a probability mixture of strategy-proof schemes each of which is either unilateral (depends on a single agent's preference) or duple (has a two-element range).
4. Use ex post efficiency to eliminate duple components: with at least three alternatives, a profile where a third alternative unanimously dominates both members of a duple range forces positive probability on a dominated alternative unless that component has weight zero.
5. Use ex post efficiency to show that each remaining unilateral component places all probability on the top alternative of its agent, and aggregate the component weights by agent to obtain $\lambda$.

## Depends on

- [Nash Implementation and Maskin Monotonicity](nash-implementation-and-maskin-monotonicity.md)

## Proof depends on

- [Nash Implementation and Maskin Monotonicity](nash-implementation-and-maskin-monotonicity.md)

## Sources

- Allan Gibbard, "Manipulation of Schemes that Mix Voting with Chance", *Econometrica* 45(3):665–681, 1977, [doi:10.2307/1911681](https://doi.org/10.2307/1911681).

# Dinur–Steurer: set cover is NP-hard to approximate within (1 − ε) ln n

Dinur and Steurer proved that set cover is NP-hard to approximate within (1 − ε) ln n, matching the greedy algorithm, through an analytical proof of parallel repetition for projection games.

**Theorem (Dinur–Steurer, 2014).** For every $\varepsilon > 0$, it is $\mathrm{NP}$-hard to approximate set cover within a factor $(1 - \varepsilon) \ln n$, where $n$ is the size of the ground set. The key ingredient is a parallel repetition bound for projection games: for every two-prover one-round projection game $G$ with value $v = \mathrm{val}(G)$ and every $k \ge 1$, the $k$-fold parallel repetition satisfies $\mathrm{val}(G^{\otimes k}) \le \bigl(2\sqrt{v}/(1 + v)\bigr)^{k/2}$, independently of the alphabet size; in particular, if $v \le 1 - \delta$ then $\mathrm{val}(G^{\otimes k}) \le (1 - \delta^2/16)^{k}$.

## Expansion

Dinur and Steurer define a relaxation $\mathrm{val}_+$ of the game value as a norm of the game's bipartite operator, show that it is multiplicative under tensor products, and compare it with the true value: $\mathrm{val} \le \mathrm{val}_+$, and if $\mathrm{val}(G) \le 1 - \varepsilon$ then $\mathrm{val}_+(G) \le 1 - \Omega(\varepsilon^2)$ for projection games. Feeding the resulting label cover with alphabet-independent soundness into Feige's partition-system reduction gives the $(1 - \varepsilon)\ln n$ hardness under $\mathrm{P} \ne \mathrm{NP}$ rather than a quasi-polynomial assumption.

Key unstated prerequisites needed before this node is ready for formalization:

- Projection games, their tensor powers and parallel repetition.
- Feige's reduction from label cover to set cover via partition systems.

## Depends on

- [Parallel repetition theorem (Raz, Holenstein)](parallel-repetition-theorem.md)
- [Lund–Yannakakis–Feige: Set Cover is NP-hard to approximate within every constant](../approximation-hardness-of-classical-problems/set-cover-hardness-of-approximation.md)

## Proof depends on

- [Parallel repetition theorem (Raz, Holenstein)](parallel-repetition-theorem.md)
- [Lund–Yannakakis–Feige: Set Cover is NP-hard to approximate within every constant](../approximation-hardness-of-classical-problems/set-cover-hardness-of-approximation.md)

## Sources

- I. Dinur and D. Steurer, "Analytical approach to parallel repetition", Proceedings of the 46th Annual ACM Symposium on Theory of Computing (STOC 2014), 624–633, [doi:10.1145/2591796.2591884](https://doi.org/10.1145/2591796.2591884) (main theorem, stated in the abstract and Section 1).

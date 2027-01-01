# Common accepted words are exactly accepting computations

Let $M$ be a total deterministic two-counter decider, $k\in\mathbb N$ and $A_1,A_2$ its [one-counter projections](counter-projections.md) for $k$. Write $\Sigma$ for the instruction alphabet of $M$ and $L(A_i)$ for the language accepted by $A_i$.

For every $w\in\Sigma^*$, we have $w\in L(A_1)\cap L(A_2)$ if and only if $w$ lists in order the instructions of a run of $M$ from $(q_0,k,0)$ to $(q_{\mathrm{acc}},0,0)$. Here $q_0$ is the start state and $q_{\mathrm{acc}}$ is the accepting state. The test is for a complete accepting run, not a prefix of one.

## Depends on

- [Total deterministic two-counter deciders](total-two-counter-deciders.md)
- [The two one-counter projections](counter-projections.md)
- [One-counter automata and one-counter nets](one-counter-automata-and-one-counter-nets.md)

## Proof depends on

- [Enabled steps](../tr-iff.md)
- [Exact-configuration acceptance](../mem-language-iff.md)

## Sources

- W. Czerwiński and S. Lasota, [*Regular separability of one counter automata*](https://arxiv.org/pdf/1701.02808v5), *Logical Methods in Computer Science* 15(2):20 (2019), §7, proof of Proposition 31, p. 20:24 (implication (a) and the disjointness argument for (b)).

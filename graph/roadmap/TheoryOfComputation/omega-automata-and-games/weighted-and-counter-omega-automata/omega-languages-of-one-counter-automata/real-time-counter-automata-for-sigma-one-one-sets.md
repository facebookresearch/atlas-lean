# Real-time Büchi counter automata for Σ¹₁ sets of infinite words

For $\sigma=\sigma_1\sigma_2\sigma_3\cdots\in\{a,b\}^\omega$ put $g(\sigma)=\sigma_1E^{20}\sigma_2E^{20^2}\sigma_3E^{20^3}\cdots$, so that the letter $\sigma_i$ is followed by $20^i$ letters $E$. Write $\sigma|m$ for the prefix of length $m$, and similarly for sequences of natural numbers.

Let $S\subseteq\mathbb N\times\{a,b\}^\omega$ be a relation for which there is a computable set $R$ of triples such that for all $z$ and $\sigma$

$$
S(z,\sigma)\iff\exists\tau\in\mathbb N^\omega\ \forall m\ge1\ \ (z,\sigma|m,\tau|m)\in R .
$$

By [Kleene's normal form](../../../computability/kleene-hyperarithmetical-sets/kleene-pi-one-one-normal-form.md), applied to complements and with $\sigma$ as a parameter, these are exactly the relations defined by a $\Sigma^1_1$ formula. Then there are an integer $k\ge1$ and a computable function that assigns to every $z\in\mathbb N$ a [real-time Büchi $k$-counter automaton](real-time-buchi-one-counter-automata.md) $\mathcal A_z$ over $\{a,b,E\}$ such that for every $\sigma\in\{a,b\}^\omega$

$$
g(\sigma)\in L(\mathcal A_z)\iff S(z,\sigma).
$$

The number $k$ of counters does not depend on $z$.

## Depends on

- [Real-time Büchi one-counter automata](real-time-buchi-one-counter-automata.md), also for Büchi automata with several counters.
- [The analytical class $\Sigma^1_n$](../../../degrees-and-hierarchies/analytical-hierarchy/is-analytical-sigma.md)

## Proof depends on

- [Kleene's normal form for lightface $\Pi^1_1$ sets](../../../computability/kleene-hyperarithmetical-sets/kleene-pi-one-one-normal-form.md)
- [Counter machines compute exactly the computable predicates](../../../equivalence-of-models/counter-decidable-iff-computable-pred.md)

## Expansion

A good expansion separates the two tasks of the automaton: at the beginning of each block of letters $E$ it updates a counter that codes the part of $\sigma$ read so far, for which the exponential length of the block leaves enough time; on the other letters it guesses $\tau$ and checks $R$ at its own speed, with idle steps allowed.

## Sources

- Olivier Finkel, "Highly Undecidable Problems For Infinite Computations", *RAIRO - Theoretical Informatics and Applications* 43(2), 2009, pp. 339–364, doi:[10.1051/ita/2009001](https://doi.org/10.1051/ita/2009001), in the numbering of arXiv:0901.0373v1, Lemmas 3.6 and 3.7 (not read; unverified), for the simulation of Turing machines on infinite words by real-time automata with eight counters on padded words. The statement for relations, with the block lengths $20^i$, is derived here.

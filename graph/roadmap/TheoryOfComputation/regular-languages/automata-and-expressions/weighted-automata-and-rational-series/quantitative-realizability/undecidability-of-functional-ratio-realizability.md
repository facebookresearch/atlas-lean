# Undecidability of realizability for functional Ratio-automata

Theorem 5.1 of Filiot, Gentilini and Raskin states that the [realizability problem for functional Ratio-automata](functional-weighted-automata-and-quantitative.md) is undecidable. A transition carries a reward $r\in\mathbb N$ and a cost $c\in\mathbb N$ with $c>0$. The value of an accepting run is its total reward divided by its total cost. In a functional automaton, all accepting runs on the same word have the same value.

Given such an automaton $A$ on a realizability arena and a nonnegative rational threshold $\nu$, the question is whether there exists a controller strategy such that every environment strategy yields a finite word $w$ whose value in the quantitative language of $A$ is strictly greater than $\nu$.

## Depends on

- [Functional weighted automata and quantitative language realizability](functional-weighted-automata-and-quantitative.md)
- [Decidability by multi-stack machines](../../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Undecidability of realizability for functional Sum- and Avg-automata](undecidability-of-functional-realizability.md)
- [Decidability transfers along mapping reductions](../../../../computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Expansion

A proof via the Avg case needs a settled transfer from functional Avg-automata with integer weights to functional Ratio-automata with natural rewards and positive natural costs. The transfer must preserve the existence of a winning controller strategy at the corresponding threshold.

## Sources

- E. Filiot, R. Gentilini and J.-F. Raskin, “Quantitative languages defined by functional automata,” *Logical Methods in Computer Science* 11(3:14), 2015, [doi:10.2168/LMCS-11(3:14)2015](https://doi.org/10.2168/LMCS-11(3:14)2015). [Journal text](https://arxiv.org/pdf/1111.0862v4#page=20), §2, pp. 5–6 (Ratio weights, values and functionality); §5, pp. 16–17 (game); §5.1, Theorem 5.1, p. 20, and the final sentence of its proof, p. 21.

# Undecidable D-class finiteness with finite D-classes in both factors

There is an inverse semigroup amalgam with inverse semigroups $S_1,S_2,U$ and embeddings $\omega_i:U\to S_i$ for $i=1,2$ such that every Green $\mathcal D$-class in each of $S_1,S_2,U$ is finite, but the following problem is undecidable.

Fix the amalgamated free product $S=S_1 *_U S_2$ and the disjoint finite generating alphabets $X_1,X_2$ of the two factors supplied by the construction. Given a nonempty signed word $w$ on $X_1\cup X_2$, is the $\mathcal D$-class of the element represented by $w$ in $S$ finite? No multi-stack Turing machine answers this question correctly on every such word, encoded by its first letter and tail.

## Remarks

The source's claims beyond the statement above. Rodaro and Silva (proof of Theorem 5, p. 19) distinguish two cases for the automaton of the input word encoding the counters. An infinite automaton rules out acceptance. In the finite case they compute the automaton and use it to decide acceptance. They do not require every nonaccepting computation to be infinite.

## Depends on

- [Amalgamated free products of presented inverse semigroups](amalgamated-free-product.md)
- [Green's D-classes](d-classes.md)
- [Nonempty signed words](../nonempty-word.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Undecidable acceptance for a fixed normalized two-counter machine](normalized-acceptance.md)
- [Encoding two-counter acceptance as equality to zero](machine-amalgam.md)
- [Uniqueness and existence of inverses in a presented inverse semigroup](../semigroup-exists-unique-inverse.md)
- [Computing the automaton of a word with finite D-class](computing-finite-automata.md)
- [Testing equality by mutual acceptance](equality-by-automata.md)

## Sources

- E. Rodaro and P. V. Silva, *Amalgams of inverse semigroups and reversible two-counter machines*, Journal of Pure and Applied Algebra 217 (2013), read as [arXiv:1105.1905v1](https://arxiv.org/abs/1105.1905v1), §4, Definitions 6–8, pp. 9–13, and §5, Proposition 4, Theorem 3 and Theorem 5 with its proof, pp. 17–19.

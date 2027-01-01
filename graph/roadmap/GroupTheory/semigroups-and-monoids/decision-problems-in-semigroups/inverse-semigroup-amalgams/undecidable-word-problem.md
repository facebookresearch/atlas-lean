# An undecidable word problem with finite R-classes in both factors

There exist finite inverse semigroup presentations of $S_1,S_2$ on disjoint alphabets $X_1,X_2$, a finite inverse semigroup presentation of $U$ on an alphabet $Y$, and computable embeddings $\omega_i:U\to S_i$ for $i=1,2$ such that:

- In each of $S_1,S_2,U$, every Green $\mathcal R$-class is finite. That is, for each element, only finitely many elements generate the same principal right ideal.
- The word problem of the inverse semigroup amalgamated free product $S_1 *_U S_2$ is undecidable.

For each $i$, an algorithm takes any nonempty signed word on $Y$ representing $u\in U$ to a nonempty signed word on $X_i$ representing $\omega_i(u)$. The amalgam is fixed. The inputs to the word problem are two nonempty signed words over $X_1\cup X_2$, each encoded by its first letter and remaining list of letters. No multi-stack Turing machine decides on all such pairs whether the words represent the same element of the product.

## Depends on

- [Amalgamated free products of presented inverse semigroups](amalgamated-free-product.md)
- [Finite inverse semigroup presentations](../is-finite-semigroup-presentation.md)
- [Decidability of the inverse semigroup word problem](../has-decidable-semigroup-word-problem.md)
- [Green's relation $\mathcal R$](../../../../TheoryOfComputation/automata-and-formal-languages/automaton-minimization-and-algebraic-theory/green-s-relations/greens-r.md)

## Proof depends on

- [Undecidable acceptance for a fixed normalized two-counter machine](normalized-acceptance.md)
- [Encoding two-counter acceptance as equality to zero](machine-amalgam.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- E. Rodaro and P. V. Silva, *Amalgams of inverse semigroups and reversible two-counter machines*, Journal of Pure and Applied Algebra 217 (2013), read as [arXiv:1105.1905v1](https://arxiv.org/abs/1105.1905v1), Theorem 1, p. 2, and Theorem 4 and its proof, p. 18; §4, Definitions 6–8 and Propositions 2–3, pp. 9–15, for the presentations and embeddings.

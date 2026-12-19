# Computing the automaton of a word with finite D-class

Fix a finite inverse semigroup presentation $\mathrm{Inv}\langle X\mid T\rangle$ of an amalgamated free product $S_1 *_U S_2$. For a nonempty signed word $w$ on $X$, let $[w]$ be its value in the product. The $\mathcal D$-class of $[w]$ is finite if and only if its Schützenberger automaton $\mathcal A(X,T;w)$ has finitely many vertices.

There is a procedure which, given $w$ with finite $\mathcal D$-class, terminates and returns this automaton as a finite labelled graph with its initial and final vertices, up to renaming the vertices. No termination guarantee for infinite classes is part of this assertion.

## Depends on

- [Amalgamated free products of presented inverse semigroups](amalgamated-free-product.md)
- [Finite inverse semigroup presentations](../is-finite-semigroup-presentation.md)
- [Green's D-classes](d-classes.md)
- [The Schützenberger automaton of a nonempty word](schutzenberger-automaton.md)

## Proof depends on

- [Uniqueness and existence of inverses in a presented inverse semigroup](../semigroup-exists-unique-inverse.md)

## Expansion

Separate the comparison of Green classes from the computation. For the latter, formalize the sequence described in §2: start with the folded path for $w$ with reverse edges, supply missing parallel paths required by relations in either direction and fold edges with the same source and label. Prove the identification of the resulting limit with the required automaton and justify effective recovery in the finite case.

## Sources

- E. Rodaro and P. V. Silva, *Amalgams of inverse semigroups and reversible two-counter machines*, Journal of Pure and Applied Algebra 217 (2013), read as [arXiv:1105.1905v1](https://arxiv.org/abs/1105.1905v1), §2, pp. 4–5, description of Stephen's sequence, and §5, proof of Theorem 5, p. 19, for the finiteness criterion and computation in the finite case.

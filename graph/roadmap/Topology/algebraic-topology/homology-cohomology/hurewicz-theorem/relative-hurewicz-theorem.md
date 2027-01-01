# Relative Hurewicz theorem: if (X, A) is (n−1)-connected with A simply connected and nonempty and n ≥ 2, then H_i(X, A) = 0 for i < n and the Hurewicz map π_n(X, A) → H_n(X, A) is an isomorphism

Let $n \ge 2$ and let $(X, A)$ be a pair of spaces with $A$ nonempty and simply connected. Suppose $(X, A)$ is $(n-1)$-connected: every path component of $X$ meets $A$, and $\pi_i(X, A, x_0) = 0$ for $1 \le i \le n-1$ and all $x_0 \in A$. Then the relative singular homology satisfies $H_i(X, A) = 0$ for all $i < n$. Moreover, for $x_0 \in A$ the relative Hurewicz map $h\colon \pi_n(X, A, x_0) \to H_n(X, A)$ is a group isomorphism. This map sends the class of $f\colon (D^n, S^{n-1}, s_0) \to (X, A, x_0)$ to $f_*(\beta)$, for a fixed generator $\beta$ of $H_n(D^n, S^{n-1})$.

## Depends on

- [n-connected pair of spaces](../../homotopy-theory/higher-homotopy-groups/n-connected-pair.md)
- [Relative singular homology of a pair of spaces](../singular-homology/relative-homology.md)
- [Relative homotopy groups of a pair of spaces](../../homotopy-theory/higher-homotopy-groups/relative-homotopy-group.md)
- [Relative Hurewicz map](relative-hurewicz-map.md)
- [Simply connected space](../../simply-connected-spaces/simply-connected.md)

## Proof depends on

- [CW approximation of pairs](../../homotopy-theory/higher-homotopy-groups/cw-approximation-pairs.md)
- [A CW pair with nonempty subcomplex is a good pair](../singular-homology/cw-pair-good-pair.md)
- [The five lemma in an abelian category](../../../../CategoryTheory/homological-algebra/complexes-and-homology/exact-sequences-and-diagram-lemmas/the-five-lemma-in-an-abelian-category/statement.md)
- [Homotopy groups of a connected CW pair and of its quotient](../../homotopy-theory/higher-homotopy-groups/cw-pair-quotient-homotopy-isomorphism.md)
- [The homology of a good pair is the reduced homology of its quotient](../singular-homology/good-pair-quotient-homology.md)
- [Long exact sequence of a pair in singular homology](../singular-homology/homology-long-exact-sequence-pair.md)
- [Long exact sequence of homotopy groups of a pair](../../homotopy-theory/higher-homotopy-groups/homotopy-les-pair.md)
- [Naturality of the Hurewicz maps](hurewicz-map-naturality.md)
- [Hurewicz theorem for (n−1)-connected spaces, n ≥ 2](hurewicz-theorem.md)
- [A weak homotopy equivalence induces isomorphisms on singular homology with any coefficients](../singular-homology/weak-equivalence-homology-isomorphism.md)

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press, 2002, Theorems 4.32 and 4.37.

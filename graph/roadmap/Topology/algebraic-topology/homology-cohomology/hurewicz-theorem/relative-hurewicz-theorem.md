# Relative Hurewicz theorem: if (X, A) is (n−1)-connected with A simply connected and nonempty and n ≥ 2, then H_i(X, A) = 0 for i < n and the Hurewicz map π_n(X, A) → H_n(X, A) is an isomorphism

Let $n \ge 2$ and let $(X, A)$ be a pair of spaces with $A$ nonempty and simply connected. Suppose $(X, A)$ is $(n-1)$-connected: every path component of $X$ meets $A$, and $\pi_i(X, A, x_0) = 0$ for $1 \le i \le n-1$ and all $x_0 \in A$. Then the relative singular homology satisfies $H_i(X, A) = 0$ for all $i < n$. Moreover, for $x_0 \in A$ the relative Hurewicz map $h\colon \pi_n(X, A, x_0) \to H_n(X, A)$ is a group isomorphism. This map sends the class of $f\colon (D^n, S^{n-1}, s_0) \to (X, A, x_0)$ to $f_*(\beta)$, for a fixed generator $\beta$ of $H_n(D^n, S^{n-1})$.

## Proof sketch

Use CW approximation of pairs, the fact that weak homotopy equivalences induce homology isomorphisms, the five lemma on the long exact sequences of homotopy and homology, and naturality of the Hurewicz map. Together they reduce the claim to a CW pair $(X, A)$. Since $(X, A)$ is $(n-1)$-connected and $A$ is $1$-connected, the quotient comparison for CW pairs makes $\pi_i(X, A) \to \pi_i(X/A)$ an isomorphism for $i \le n$, so $X/A$ is $(n-1)$-connected. A CW pair is a good pair, so $H_i(X, A) \cong \tilde H_i(X/A)$. The Hurewicz theorem for $X/A$, with naturality of Hurewicz maps under the quotient map, gives the claim; the Hurewicz maps involved are natural for compatible choices of the generators of $H_n(D^n, S^{n-1})$. In the lowest case $n = 2$, where $\pi_1(A) = \pi_1(X) = 0$, the pointed set $\pi_1(X, A)$ is a single point and $\pi_2(X, A)$ is a quotient of the abelian group $\pi_2(X)$, so the five lemma is applied to abelian groups only.

## Depends on

- [n-connected pair of spaces](../../homotopy-theory/higher-homotopy-groups/n-connected-pair.md)
- [Relative singular homology of a pair of spaces](../singular-homology/relative-homology.md)
- [Relative homotopy groups of a pair of spaces](../../homotopy-theory/higher-homotopy-groups/relative-homotopy-group.md)
- [Relative Hurewicz map](relative-hurewicz-map.md)
- [Simply connected space](../../simply-connected-spaces/simply-connected.md)

## Proof depends on

- [Homotopy groups of a connected CW pair and of its quotient](../../homotopy-theory/higher-homotopy-groups/cw-pair-quotient-homotopy-isomorphism.md)
- [The homology of a good pair is the reduced homology of its quotient](../singular-homology/good-pair-quotient-homology.md)
- [Long exact sequence of a pair in singular homology](../singular-homology/homology-long-exact-sequence-pair.md)
- [Long exact sequence of homotopy groups of a pair](../../homotopy-theory/higher-homotopy-groups/homotopy-les-pair.md)
- [Naturality of the Hurewicz maps](hurewicz-map-naturality.md)
- [Hurewicz theorem for (n−1)-connected spaces, n ≥ 2](hurewicz-theorem.md)
- [A weak homotopy equivalence induces isomorphisms on singular homology with any coefficients](../singular-homology/weak-equivalence-homology-isomorphism.md)
- [CW approximation of pairs: for every pair of spaces $(X, A)$ there are a CW pair $(Z, C)$ and a map of pairs $(Z, C) \to (X, A)$ restricting to weak homotopy equivalences $Z \to X$ and $C \to A$](../../homotopy-theory/higher-homotopy-groups/cw-approximation-pairs.md)
- [A CW pair $(X, A)$, with $A$ a nonempty subcomplex of the CW complex $X$, is a good pair: $A$ is closed and is a deformation retract of a neighborhood of it in $X$](../singular-homology/cw-pair-good-pair.md)
- [Original Grp Cat five Lemma](../../../../Algebra/not-yet-classified/exactness-transport/original-grp-cat-five-lemma.md)

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press, 2002, Theorems 4.32 and 4.37.

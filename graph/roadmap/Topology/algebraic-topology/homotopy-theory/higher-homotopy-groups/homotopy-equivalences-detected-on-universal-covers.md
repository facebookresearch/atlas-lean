# Homotopy equivalences of CW complexes are detected by the fundamental group and the homology of universal covers

Let $f : X \to Y$ be a continuous map between connected [CW complexes](../cw-complex.md), let $x_0 \in X$, let $p : \widetilde X \to X$ and $q : \widetilde Y \to Y$ be [universal covers](../../covering-spaces-and-quotient-coverings/exists-is-covering-map-simply-connected.md), and let $\tilde f : \widetilde X \to \widetilde Y$ be a lift of $f \circ p$.

1. The map $f$ is a [homotopy equivalence](../mapping-cylinders/homotopy-equivalence.md) if and only if

    - $f_* : \pi_1(X, x_0) \to \pi_1(Y, f(x_0))$ is an isomorphism, and
    - $\tilde f_* : H_k(\widetilde X; \mathbb Z) \to H_k(\widetilde Y; \mathbb Z)$ is an isomorphism for all $k$.

2. Let $\Lambda$ be the [local system](../../homology-cohomology/local-coefficients.md) on $Y$ whose group at $y$ is the free abelian group on $q^{-1}(y)$, with the transport given by the lifts of paths; its groups are free of rank one over $\mathbb Z[\pi_1(Y)]$. If $f_*$ is an isomorphism on $\pi_1$, then the second condition in item 1 holds if and only if $f$ induces isomorphisms

    $$
    H_k(X; f^* \Lambda) \longrightarrow H_k(Y; \Lambda) \qquad (k \ge 0)
    $$

    on [homology with local coefficients](../../homology-cohomology/homology-with-local-coefficients.md). Here $f^* \Lambda$ is the local system on $X$ with the group $\Lambda_{f(x)}$ at $x$, whose transport along a path $\gamma$ in $X$ is the transport of $\Lambda$ along $f \circ \gamma$. The homomorphism is induced by the chain map that sends a singular simplex $\sigma$ of $X$ with the coefficient $a$ to the simplex $f \circ \sigma$ of $Y$ with the same coefficient $a$.

For simply connected $X$ and $Y$, item 1 says that a map which is an isomorphism on integral homology is a homotopy equivalence.

## Depends on

- [CW complexes](../cw-complex.md)
- [Homotopy equivalence](../mapping-cylinders/homotopy-equivalence.md)
- [Existence of universal covering spaces](../../covering-spaces-and-quotient-coverings/exists-is-covering-map-simply-connected.md)
- [Integral singular homology](../../homology-cohomology/hurewicz-theorem/integral-homology.md)
- [Local coefficient systems](../../homology-cohomology/local-coefficients.md)
- [Singular homology with local coefficients](../../homology-cohomology/homology-with-local-coefficients.md)

## Proof depends on

- [Whitehead’s theorem: a weak homotopy equivalence of CW complexes is a homotopy equivalence](whitehead-theorem.md)
- [Relative Hurewicz theorem: if (X, A) is (n−1)-connected with A simply connected and nonempty and n ≥ 2, then H_i(X, A) = 0 for i < n and the Hurewicz map π_n(X, A) → H_n(X, A) is an isomorphism](../../homology-cohomology/hurewicz-theorem/relative-hurewicz-theorem.md)
- [Long exact sequence of homotopy groups of a pair](homotopy-les-pair.md)
- [Long exact sequence of a pair in singular homology](../../homology-cohomology/singular-homology/homology-long-exact-sequence-pair.md)
- [The mapping cylinder deformation retracts onto its target](../mapping-cylinders/deformation-retraction.md)
- [A homotopy equivalence f: X → Y induces isomorphisms π_n(X, x_0) → π_n(Y, f(x_0)) for every n and every basepoint](homotopy-equivalence-homotopy-groups.md)
- [A weak homotopy equivalence induces isomorphisms on singular homology with any coefficients](../../homology-cohomology/singular-homology/weak-equivalence-homology-isomorphism.md)
- [Is Serre Fibration of is Covering Map](../serre-fibrations/is-serre-fibration-of-is-covering-map.md), for the higher homotopy groups of a cover

## Expansion

A good expansion applies the relative Hurewicz theorem to the mapping cylinder of $\tilde f$. For item 2 it identifies the singular chains with coefficients in $\Lambda$ with the singular chains of $\widetilde Y$. First compare the statement with the places in Hatcher's book that are cited below.

## Sources

- A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, <https://pi.math.cornell.edu/~hatcher/AT/AT.pdf>, Section 4.2, Exercise 12, pp. 389–390, for the "if" direction of item 1 and its form with coefficients in the group ring; Corollary 4.33, p. 367, for simply connected complexes; Example 3H.2, p. 329, for the homology of the universal cover as homology with coefficients in the group ring (not read; unverified).
- The "only if" direction, the form of item 2 and the proof given with this page are derived here.

# A map of simply connected CW complexes inducing isomorphisms on integral homology is a homotopy equivalence

Let $X$ and $Y$ be simply connected CW complexes and let $f\colon X \to Y$ be a continuous map. Suppose that for every $n \ge 0$ the induced homomorphism $f_*\colon H_n(X) \to H_n(Y)$ on singular homology with integer coefficients is an isomorphism. Then $f$ is a homotopy equivalence: there is a continuous map $g\colon Y \to X$ such that $g \circ f$ is homotopic to the identity of $X$ and $f \circ g$ is homotopic to the identity of $Y$.

## Expansion

Missing proof prerequisite: Whitehead's theorem, that a map of connected CW complexes inducing isomorphisms on all homotopy groups is a homotopy equivalence (Hatcher, Theorem 4.5, p. 346).

## Depends on

- [Simply connected space](simply-connected.md)
- [CW complexes](../homotopy-theory/cw-complex.md)
- [Continuous map](../../topological-spaces/continuous-map.md)
- [Integral singular homology](../homology-cohomology/hurewicz-theorem/integral-homology.md)
- [Homomorphisms $f_*\colon H_n(X, A; G) \to H_n(Y, B; G)$ induced on relative singular homology by a continuous map of pairs $f\colon (X, A) \to (Y, B)$](../homology-cohomology/singular-homology/relative-homology-induced-homomorphism.md)
- [Homotopy of continuous maps](../homotopy-theory/homotopy.md)

## Proof depends on

- [The mapping cylinder $M_f$ of a map $f\colon X \to Y$ deformation retracts onto $Y$, by a retraction $r\colon M_f \to Y$ with $r \circ i = f$ for the inclusion $i\colon X \to M_f$](../homotopy-theory/mapping-cylinder-deformation-retracts-onto-target.md)
- [Relative Hurewicz theorem: if (X, A) is (n−1)-connected with A simply connected and nonempty and n ≥ 2, then H_i(X, A) = 0 for i < n and the Hurewicz map π_n(X, A) → H_n(X, A) is an isomorphism](../homology-cohomology/hurewicz-theorem/relative-hurewicz-theorem.md)
- [Long exact sequence of a pair in singular homology](../homology-cohomology/singular-homology/homology-long-exact-sequence-pair.md)
- [Long exact sequence of homotopy groups of a pair](../homotopy-theory/higher-homotopy-groups/homotopy-les-pair.md)
- [A homotopy equivalence between topological spaces induces isomorphisms on all singular homology groups](../homology-cohomology/singular-homology/homotopy-equivalence-homology-isomorphism.md)
- [A homotopy equivalence f: X → Y induces isomorphisms π_n(X, x_0) → π_n(Y, f(x_0)) for every n and every basepoint](../homotopy-theory/higher-homotopy-groups/homotopy-equivalence-homotopy-groups.md)

## Sources

- Allen Hatcher, *Algebraic Topology*, the author's online edition (PDF dated 26 October 2022), [§4.2, Corollary 4.33, p. 367](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=376).

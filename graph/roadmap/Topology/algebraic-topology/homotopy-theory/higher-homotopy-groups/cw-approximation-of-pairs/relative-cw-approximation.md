# Relative CW approximation

Let $A$ be a [CW complex](../../cw-complex.md), let $X$ be a [topological space](../../../../topological-spaces/topological-space.md), and let $f \colon A \to X$ be a [continuous map](../../../../topological-spaces/continuous-map.md). Then there exist a CW complex $Z$ obtained from $A$ by attaching cells (so containing $A$ as a [subcomplex](../../cw-subcomplex.md)) and a [weak homotopy equivalence](../weak-homotopy-equivalence.md) $\tilde f \colon Z \to X$ whose restriction to $A$ equals $f$.

## Depends on

- [CW complexes](../../cw-complex.md)
- [Subcomplex of a CW complex: a closed subspace that is a union of cells; a CW pair $(X, A)$](../../cw-subcomplex.md)
- [Topological space](../../../../topological-spaces/topological-space.md)
- [Continuous map between topological spaces](../../../../topological-spaces/continuous-map.md)
- [Weak homotopy equivalence: a map f: X → Y inducing isomorphisms π_n(X, x_0) → π_n(Y, f(x_0)) for all n ≥ 0 and all basepoints x_0](../weak-homotopy-equivalence.md)

## Proof depends on

- [A CW pair (X, A) in which every cell of X − A has dimension greater than n is n-connected](../cw-pair-high-cells-connected.md)
- [Long exact sequence of homotopy groups of a pair](../homotopy-les-pair.md)

## Expansion

- Prove that given a continuous map $f \colon A \to X$ from a CW complex $A$ and an integer $k \ge 0$, attaching $k$-cells to $A$ produces a CW complex $B \supseteq A$ and an extension $\tilde f \colon B \to X$ inducing an injection on $\pi_{k-1}(B, a_\gamma) \to \pi_{k-1}(X, f(a_\gamma))$ (when $k > 0$) and a surjection on $\pi_k(B, a_\gamma) \to \pi_k(X, f(a_\gamma))$ for a chosen $0$-cell $a_\gamma$ in each path component of $A$ (Hatcher, *Algebraic Topology*, Section 4.1, induction step $(*)$ preceding Proposition 4.13, pp. 352–353).
- Prove that every compact subset of a CW complex is contained in a finite subcomplex (Hatcher, *Algebraic Topology*, Appendix, Proposition A.1, p. 520).

## Sources

- Allen Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 4.1, Proposition 4.13 and Remark following Proposition 4.13, pp. 352–353; author's online edition, <https://pi.math.cornell.edu/~hatcher/AT/ATch4.pdf>.

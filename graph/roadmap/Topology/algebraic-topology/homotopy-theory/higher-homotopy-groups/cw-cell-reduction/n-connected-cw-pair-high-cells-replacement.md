# Replacing an $n$-connected CW pair by high-dimensional relative cells

Let $n \ge 0$ be an integer and let $(X, A)$ be an [$n$-connected](../n-connected-pair.md) [CW pair](../../cw-subcomplex.md). Then there exists a [CW complex](../../cw-complex.md) $Z$ containing $A$ as a subcomplex such that $(Z, A)$ is homotopy equivalent to $(X, A)$ relative to $A$ and every cell of $Z \setminus A$ has dimension greater than $n$.

## Depends on

- [CW complexes](../../cw-complex.md)
- [Subcomplex of a CW complex: a closed subspace that is a union of cells; a CW pair $(X, A)$](../../cw-subcomplex.md)
- [n-connected pair of spaces](../n-connected-pair.md)

## Proof depends on

- [Weak homotopy equivalence: a map f: X → Y inducing isomorphisms π_n(X, x_0) → π_n(Y, f(x_0)) for all n ≥ 0 and all basepoints x_0](../weak-homotopy-equivalence.md)
- [A CW pair (X, A) in which every cell of X − A has dimension greater than n is n-connected](../cw-pair-high-cells-connected.md)
- [Long exact sequence of homotopy groups of a pair](../homotopy-les-pair.md)
- [Cellular approximation theorem: every map of CW complexes is homotopic to a cellular map, by a homotopy that is stationary on any subcomplex on which the map is already cellular](../../cellular-approximation-theorem.md)
- [The mapping cylinder $M_f$ of a map $f\colon X \to Y$ deformation retracts onto $Y$, by a retraction $r\colon M_f \to Y$ with $r \circ i = f$ for the inclusion $i\colon X \to M_f$](../../mapping-cylinder-deformation-retracts-onto-target.md)

## Expansion

- Define homotopy equivalence of pairs relative to a subspace $A$ (used without definition in Hatcher, *Algebraic Topology*, Section 4.1, Proposition 4.15, p. 353).
- Define the mapping cylinder $M_f$ of a continuous map $f \colon Z \to X$ (used without definition in Hatcher, *Algebraic Topology*, Section 4.1, proof of Proposition 4.15, pp. 353–354).
- Define deformation retraction of a space onto a subspace relative to a subcomplex $A$ (used without definition in Hatcher, *Algebraic Topology*, Section 4.1, proof of Proposition 4.15, p. 354).
- Prove that a weak homotopy equivalence between CW complexes is a homotopy equivalence (Hatcher, *Algebraic Topology*, Section 4.1, Theorem 4.5, p. 346).
- Prove that if $(W, Z)$ is a CW pair with $\pi_i(W, Z, z_0) = 0$ for all $i$ and all basepoints $z_0 \in Z$, then $Z$ is a deformation retract of $W$ (Hatcher, *Algebraic Topology*, Section 4.1, Theorem 4.5, p. 346).
- Prove that given a continuous map $f \colon A \to X$ from a CW complex $A$ and an integer $k \ge 0$, attaching $k$-cells to $A$ yields a CW complex $B \supseteq A$ and an extension $\tilde f \colon B \to X$ inducing an injection on $\pi_{k-1}(B, a_\gamma) \to \pi_{k-1}(X, f(a_\gamma))$ (when $k > 0$) and a surjection on $\pi_k(B, a_\gamma) \to \pi_k(X, f(a_\gamma))$ for a chosen $0$-cell $a_\gamma$ in each path component of $A$ (Hatcher, *Algebraic Topology*, Section 4.1, induction step $(*)$ preceding Proposition 4.13, pp. 352–353).
- Prove that for a cellular map $f \colon (Z, A) \to (X, A)$ fixing $A$, collapsing $\{a\} \times [0,1]$ to $a$ for each $a \in A$ inside the mapping cylinder $M_f = ((Z \times [0,1]) \sqcup X) / ((z, 1) \sim f(z))$ yields a CW complex $W$ containing $X$ and $Z$ as subcomplexes that deformation retracts onto $X$ relative to $A$ (used without proof in Hatcher, *Algebraic Topology*, Section 4.1, proof of Proposition 4.15, pp. 353–354).

## Sources

- Allen Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 4.1, Proposition 4.15, pp. 353–354; author's online edition, <https://pi.math.cornell.edu/~hatcher/AT/ATch4.pdf>.

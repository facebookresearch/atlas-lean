# Determinant lines of Spin-c lifts

Let $(M,g)$ be a smooth oriented paracompact Riemannian $n$-manifold, $n\ge1$,
and let $L\to M$ be a Hermitian line. There is a $\mathrm{Spin}^c$ structure on
$M$ with determinant isomorphic to $L$ if and only if

$$
c_1(L)\bmod 2=w_2(TM)\quad\text{in }H^2(M;\mathbb Z/2).
$$

Equivalently, the image of the determinant first Chern class on isomorphism
classes of lifts is exactly the set of integral lifts of $w_2(TM)$. The
determinant character is $[s,z]\mapsto z^2$.

## Depends on

- [Spin-c structures and determinant lines](spinc-structure-on-oriented-riemannian-manifold.md)
- [The central extension and unitary lift](../pin-spin-and-spin-c-groups/spinc-group-and-exact-sequences.md)
- [First Chern class and tensor product of Hermitian lines](../../../../Geometry/differential-geometry/differentiable-manifolds/vector-bundles/local-coordinates-of-smooth-bundle-sections/chern-weil-and-characteristic-classes/chern-class-of-hermitian-lines.md)
- [Singular cohomology with coefficients](../../../../Topology/algebraic-topology/homology-cohomology/singular-cohomology-coefficients.md)

## Proof depends on

- [Spin-c lifts with a specified line](../../../../Geometry/differential-geometry/differentiable-manifolds/vector-bundles/local-coordinates-of-smooth-bundle-sections/chern-weil-and-characteristic-classes/spin-c-lifts-with-a-specified-line.md): existence with determinant isomorphic to $L$ is equivalent to a spin structure on $TM\oplus L_{\mathbb R}$, with $L_{\mathbb R}$ the real plane underlying $L$. No determinant isomorphism or trivialization is part of the lift.
- [Spin obstruction for an oriented vector bundle](../../../../Geometry/differential-geometry/differentiable-manifolds/vector-bundles/local-coordinates-of-smooth-bundle-sections/chern-weil-and-characteristic-classes/spin-obstruction-for-oriented-vector-bundles.md): the oriented sum has rank $n+2\ge3$, so the obstruction is $w_2(TM\oplus L_{\mathbb R})$, even when $n=1$.
- [Whitney sum formula for Stiefel–Whitney classes](../../../../Geometry/differential-geometry/differentiable-manifolds/vector-bundles/local-coordinates-of-smooth-bundle-sections/chern-weil-and-characteristic-classes/whitney-sum-for-stiefel-whitney-classes.md): the degree-two class of the sum is $w_2(TM)+w_1(TM)\smile w_1(L_{\mathbb R})+w_2(L_{\mathbb R})$.
- [Reduction of Chern classes modulo two](../../../../Geometry/differential-geometry/differentiable-manifolds/vector-bundles/local-coordinates-of-smooth-bundle-sections/chern-weil-and-characteristic-classes/chern-classes-reduce-to-stiefel-whitney-classes.md): $w_1(L_{\mathbb R})=0$ kills the mixed term and $w_2(L_{\mathbb R})=c_1(L)\bmod 2$.
- [Classification of Hermitian lines by the first Chern class](../../../../Geometry/differential-geometry/differentiable-manifolds/vector-bundles/local-coordinates-of-smooth-bundle-sections/chern-weil-and-characteristic-classes/chern-class-of-hermitian-lines.md): every integral lift of $w_2(TM)$ occurs as the first Chern class of a Hermitian line.

## Sources

- Robert E. Gompf, [*$\mathrm{Spin}^c$-structures and homotopy equivalences*](https://arxiv.org/pdf/math/9705218v2), Geometry & Topology 1 (1997), 41–50, proof of Proposition 1, p. 45, with empty subcomplex, and Examples 2(a)–(b), p. 46.
- Dietmar Salamon, [*Spin Geometry and Seiberg-Witten Invariants*](https://web.archive.org/web/20260403041221/https://people.math.ethz.ch/~salamon/PREPRINTS/witsei.pdf), ETH Zürich notes, August 1999, §5.1, pp. 153–154, and Theorem 5.8(i)–(ii), p. 157, for even rank.
- Daniel S. Freed and Edward Witten, [*Anomalies in String Theory with D-Branes*](https://arxiv.org/pdf/hep-th/9907189v2), Asian Journal of Mathematics 3 (1999), arXiv:hep-th/9907189v2, §1, pp. 5–6, (1.5)–(1.6) and the paragraph on prescribed integral lifts.

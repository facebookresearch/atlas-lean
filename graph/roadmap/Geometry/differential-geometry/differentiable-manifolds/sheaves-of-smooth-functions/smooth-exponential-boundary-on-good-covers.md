# The smooth exponential boundary on good covers

Let $U=(U_i)$ be a good open cover of a paracompact smooth manifold $M$:
every nonempty finite intersection is contractible. Write $\mathcal R$ and
$\mathcal T$ for the sheaves of smooth functions with values in $\mathbb R$
and the complex unit circle $U(1)$, respectively. Put $e(t)=\exp(2\pi i t)$.
Use Čech cochains on all ordered tuples, with differential $\delta$ the
alternating sum of restrictions starting with a plus sign, written
multiplicatively for $\mathcal T$.

For every $q\ge 1$ the connecting map of
$0\to\mathbb Z\to\mathcal R\xrightarrow{e}\mathcal T\to 1$ is an
isomorphism

$$
\check H^q(U,\mathcal T)\longrightarrow
\check H^{q+1}(U,\mathbb Z)\cong H^{q+1}(M;\mathbb Z),
\qquad [g]\longmapsto [\delta f],\qquad e(f)=g.
$$

Here $f$ is any smooth real lift on the intersections. The integer
coefficients are locally constant; the last identification is the good
cover comparison with singular cohomology and respects refinements.

Let $\rho$ be a smooth partition of unity with closed supports
$\operatorname{supp}\rho_i\subseteq U_i$. On real cochains of positive degree put

$$
(H_\rho u)_{i_0\ldots i_{p-1}}=\sum_j \rho_j u_{j i_0\ldots i_{p-1}}
\qquad (u\in C^p(U,\mathcal R)),
$$

with each summand zero off $U_j$. The inverse sends an integer cocycle
$c$ of degree $q+1$ to the class of $S_\rho(c)=e(H_\rho c)$.
For a good open refinement $V_a\subseteq U_{r(a)}$ with its own subordinate
smooth partition $\sigma$, write $r^*$ for restriction along $r$. The
representatives satisfy the cochain identity

$$
r^* S_\rho(c)\, S_\sigma(r^*c)^{-1}
=\delta\bigl(e(H_\sigma r^* H_\rho c)\bigr).
$$

## Depends on

- [Contractible spaces](../../../../Topology/algebraic-topology/homotopy-theory/contractibility-and-local-contractibility/contractible-space.md)
- [Smooth maps on open subsets as sections](the-sheaf-of-smooth-maps-to-a-charted-space/statement.md)
- [The Čech complex of a presheaf](../../../../CategoryTheory/sites-and-sheaves/sheaf-cohomology-hypercovers-and-torsors/cech-complex-of-a-presheaf.md)
- [Complex exponential in real coordinates](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-in-real-coordinates.md)
- [Smooth partition of unity on a set](../smooth-bump-functions-and-partitions-of-unity/smooth-partition-of-unity/smooth-partition-of-unity-on-a-set.md)
- [Singular cohomology with coefficients](../../../../Topology/algebraic-topology/homology-cohomology/singular-cohomology-coefficients.md)

## Proof depends on

- [Equality of unit-circle exponentials](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/equality-of-unit-circle-exponentials.md)
- [Lifting paths through a covering map](../../../../Topology/algebraic-topology/homotopy-theory/homotopy-lifting-for-covering-spaces/recognizing-a-path-lift.md)
- [Existence of smooth partitions of unity](../smooth-bump-functions-and-partitions-of-unity/partition-of-unity-existence.md)
- [Small singular chains for a cover](../../../../Topology/algebraic-topology/homology-cohomology/small-singular-chains.md)
- [Homotopy invariance of singular cohomology](../../../../Topology/algebraic-topology/spectral-sequences/cohomology-homotopy-invariance.md)

## Expansion

Isolate the comparison of integer Čech cochains with small singular
cochains, the smooth real lifts on contractible intersections, and the
compatibility of the inverse representatives under a change of partition
and cover.

## Sources

The inverse and its refinement formula are derived here. For the sheaf
convention and the degree-two application to the lifting obstruction:

- Michael K. Murray, *An Introduction to Bundle Gerbes*, The Many Facets of Geometry (2010), arXiv:0712.1651v3, pp. 2 and 4 for the sheaf convention, p. 8 for the cohomology identification and §6.1, pp. 13–14, for the cocycle and vanishing criterion.

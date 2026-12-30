# Smooth homotopy invariance of degree

Let $M$ and $N$ be closed oriented smooth real manifolds of the same dimension $n\ge 1$, Hausdorff and second countable, with $N$ nonempty and connected. Let $H:[0,1]\times M\to N$ be smooth up to the boundary and set $f_i(x)=H(i,x)$ for $i=0,1$. The degrees defined by integration satisfy

$$
D(f_0)=D(f_1).
$$

## Remarks

- Guillemin (Definition 4.7.8 and Theorem 4.7.9, p. 206) treats proper smooth maps between oriented Euclidean submanifolds of equal dimension with connected target. The degrees agree for a proper smooth homotopy: the inverse image of every compact set under the map on the whole cylinder must be compact.
- **Counterexample.** Proper endpoints do not suffice: on the real line $(t,x)\mapsto(1-2t)x$ joins the identity to reflection but the inverse image of zero is not compact.
- Čap (§4.11, p. 85) describes degree for proper smooth maps between connected oriented manifolds of equal dimension using [compactly supported forms and proper pullback](../compactly-supported-forms-and-duality/proper-pullback-and-gluing-by-zero.md).

## Depends on

- [Closed manifold](../../../../../Topology/manifolds-geometric-topology/closed-topological-manifold.md)
- [Connected space](../../../../../Topology/general-topology/connectedness/connected-space.md)
- [Smooth manifold](../../smooth-structures/smooth-manifold/manifold-of-smoothness-class-n.md)
- [Smooth orientation](../orientations-of-manifolds/is-smooth-orientation.md)
- [Smooth map](../../smooth-maps-between-manifolds/smooth-map-between-manifolds/map-of-class-cn.md)
- [Homotopy](../../../../../Topology/algebraic-topology/homotopy-theory/homotopy.md), with the interval first.
- [A closed interval is a manifold with boundary](../../standard-examples/half-spaces-quadrants-and-intervals/closed-interval-is-a-manifold-with-boundary.md)
- [Product of manifolds](../../smooth-structures/smooth-manifold/product-of-two-manifolds.md)
- [The multiplier of the top-form integral](degree-as-integral-multiplier.md)

## Proof depends on

- [The de Rham complex and vanishing of forms above the dimension](../compactly-supported-forms-and-duality/de-rham-cohomology/de-rham-complex-and-cohomology.md)
- [Homotopic pullbacks have equal integrals](homotopic-pullback-integrals.md)
- [The integral formula and uniqueness of the multiplier](degree-as-integral-multiplier.md)

## Sources

- Frédéric Paulin, *Géométrie différentielle élémentaire*, ENS, 2006–07, §6.6.1, remark (4), p. 271 (not read; unverified), here for a smooth homotopy.
- Victor Guillemin, [*Theory of Differential Forms*, ch. 4](https://math.mit.edu/classes/18.952/2015SP/docs/chapter4.pdf#page=65), MIT 18.952, spring 2015, Definition 4.1.3, p. 143, Definition 4.7.8 and Theorem 4.7.9, p. 206, for proper homotopies with the interval last.
- Andreas Čap, [*Analysis on Manifolds*](https://www.mat.univie.ac.at/~cap/files/AnaMF.pdf), University of Vienna, spring 2024, §4.11, p. 85, for the proper-map comparison.
- R. Sjamaar, [*Manifolds and Differential Forms*](https://pi.math.cornell.edu/~sjamaar/manifolds/manifold.pdf#page=136), revised 2017, §10.2, Thm. 10.10, p. 130 (not read; unverified).
- Tau Ceti Project, [integral formula for a proper smooth map and a compactly supported top form](https://github.com/TauCetiProject/TauCeti/blob/451e4f3361f10fa454e7fe85b0ad62bdf0066c86/TauCeti/Geometry/Manifold/Degree/Global.lean#L94-L154) (not read; unverified).

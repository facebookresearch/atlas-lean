# Van der Corput's theorem on lattice points in symmetric convex sets

Let $E$ be a real vector space of finite dimension $m$ with an additive Haar measure $\mu$, let $L\subseteq E$ be a lattice, a discrete subgroup that spans $E$, with a bounded measurable fundamental domain $F$ and covolume $\operatorname{covol}(L)=\mu(F)$, and let $K\subseteq E$ be a measurable convex set with $-K=K$ and $\mu(K)<\infty$. Let $k\ge0$ be an integer.

1. If $\mu(K)>k\,2^m\operatorname{covol}(L)$, then $K$ contains $k$ pairs $\pm v_1,\dots,\pm v_k$ of nonzero points of $L$, all $2k$ points being different. So $\#(K\cap L)\ge2k+1$.
2. If $m\ge1$, $K$ is compact and not empty, and $\mu(K)\ge k\,2^m\operatorname{covol}(L)$, then the same holds.

So, with $V=\mu(K)/(2^m\operatorname{covol}(L))$,

$$
\#(K\cap L)\ge2\lceil V\rceil-1,\qquad\text{and}\qquad\#(K\cap L)\ge2\lfloor V\rfloor+1\quad\text{if }K\text{ is as in item 2.}
$$

For $k=1$ item 1 is [Minkowski's convex body theorem](minkowski-convex-body-theorem.md).

## Depends on

- [Convex set](../../../Geometry/convex-geometry/convex-set.md)
- [Haar measure](../../../MeasureTheory/haar-measure/is-haar-measure.md)
- [A fundamental domain for translates modulo null sets](../../../MeasureTheory/haar-measure/fundamental-domains/fundamental-domains-up-to-null-sets/a-fundamental-domain-for-translates-modulo-null.md)
- [Blichfeldt's theorem on lattice translates in a set of finite measure](points-with-many-lattice-translates-in-a-set.md), for the same conventions on lattices and covolumes

## Proof depends on

- [Blichfeldt's theorem on lattice translates in a set of finite measure](points-with-many-lattice-translates-in-a-set.md), for the set $\frac12K$
- [Haar measure of a dilate](../../../MeasureTheory/haar-measure/haar-measure-of-a-dilate.md)

## Related results

- Main proves the bound of item 2 for the lattice $\mathbb Z^n$ in $\mathbb R^n$ with Lebesgue measure and a compact convex body: `MetaMathlibExt.symmetric_convex_lattice_count_ge_van_der_corput_floor_bound` in `MathlibExt.NumberTheory.VanDerCorputClosedBodyCount`, $\#(K\cap\mathbb Z^n)\ge2\lfloor\operatorname{Vol}(K)/2^n\rfloor+1$. This page extends it to a general lattice and an additive Haar measure, and adds the strict bound of item 1 for measurable convex sets of finite measure.

## Expansion

The proof takes differences with the smallest of $k+1$ points of $\frac12K$ in an order on $E$ that is compatible with addition. A source check compares the statement with the places below.

## Sources

- J. W. S. Cassels, *An Introduction to the Geometry of Numbers*, Springer, 1959, Chapter III, Theorem II, for items 1 and 2.
- J. G. van der Corput, *Verallgemeinerung einer Mordellschen Beweismethode in der Geometrie der Zahlen*, Acta Arithmetica 1 (1935), 62–66, as background.

The proof is derived here.

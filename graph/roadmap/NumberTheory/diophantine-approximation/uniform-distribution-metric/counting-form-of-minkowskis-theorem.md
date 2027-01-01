# Counting form of Minkowski's convex body theorem

Let $E$ be a real vector space of finite dimension $m$ with an additive Haar measure $\mu$, let $L \subseteq E$ be a lattice, a discrete subgroup that spans
$E$, with covolume $\operatorname{covol}(L) = \mu(F)$ for a bounded measurable fundamental domain $F$, and let $K \subseteq E$ be a measurable convex set with
$-K = K$ and $\mu(K) < \infty$. Then

$$
\#(K \cap L) \ge \frac{\mu(K)}{2^m \operatorname{covol}(L)} .
$$

For a free $\mathbb{Z}$-module $M$ of rank $m$ with a norm on $M_\mathbb{R}$ and the open unit ball $K$, this gives
$\log \#\{x \in M : \lVert x \rVert < 1\} \ge \log\bigl(\mu(K)/\operatorname{covol}(M)\bigr) - m \log 2$.

## Depends on

- [Convex set](../../../Geometry/convex-geometry/convex-set.md)
- [Haar measure](../../../MeasureTheory/haar-measure/is-haar-measure.md)
- [A fundamental domain for translates modulo null sets](../../../MeasureTheory/haar-measure/fundamental-domains/fundamental-domains-up-to-null-sets/a-fundamental-domain-for-translates-modulo-null.md)

## Proof depends on

- [Van der Corput's theorem on lattice points in symmetric convex sets](pairs-of-lattice-points-in-symmetric-convex-sets.md), which gives the sharper bound $2\lceil\mu(K)/(2^m\operatorname{covol}(L))\rceil-1$

## Expansion

The averaging step and the sharper bounds have pages: [Blichfeldt's theorem](points-with-many-lattice-translates-in-a-set.md) and [van der Corput's theorem](pairs-of-lattice-points-in-symmetric-convex-sets.md), with the bound for compact $K$. It remains to compare the inequality with the place in the article cited below.

## Related topics

- [Minkowski's convex body theorem](minkowski-convex-body-theorem.md): one nonzero lattice point under a condition on the measure of $K$.

## Sources

- X. Yuan, "Big line bundles over arithmetic varieties", *Inventiones Mathematicae* 173 (2008), 603–649, Remark 2 after Definition 2.1 and Proposition 2.6 (1), in the numbering of
  arXiv:math/0612424v2, for the inequality (not read; unverified). The form given here and its proof are derived here.

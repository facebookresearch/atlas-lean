# Essential constancy of an invariant square integrable function

Let $G$ be a locally compact Hausdorff group with a regular left Haar measure $\mu$
on its Borel sets. Let $\xi\in L^2(G,\mu;\mathbb C)$. Suppose that for every $g\in G$,

$$
\xi(g^{-1}x)=\xi(x) \quad\text{for }\mu\text{-almost every }x\in G.
$$

The exceptional null set may depend on $g$. Then there is a single $c\in\mathbb C$
such that $\xi(x)=c$ for $\mu$-almost every $x$. This includes the zero function and
does not require $\mu(G)$ to be finite.

## Depends on

- [Topological group](../../../Topology/topological-groups/topological-group.md)
- [Haar measure](../../../MeasureTheory/haar-measure/is-haar-measure.md)
- [Regular measure](../../../MeasureTheory/measures/regular-measures/radon-measures/regular.md)
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Proof depends on

- [Haar Left Regular ae eq](../../../Analysis/operator-algebras/c-star-dynamical-systems/haar-regular-representation/haar-left-regular-ae-eq.md), for translation of representatives.
- [Tychonoff's theorem](../../../Topology/compactness/tychonoff-theorem.md)
- [The continuous image of a compact space is compact](../../../Topology/compactness/compact-image.md)
- [Uniqueness of regular left-invariant measures up to a scalar](../../../MeasureTheory/haar-measure/existence-and-uniqueness-of-haar-measure/is-mul-left-invariant-eq-smul-of-regular.md)
- [Simple functions are dense in $L^p$](../../../MeasureTheory/lp-spaces/density-of-simple-functions-in-lp/lp-simple-functions-dense.md)
- [Urysohn's lemma](../../../Topology/general-topology/urysohn-lemma.md)
- [Fubini's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)

## Expansion

Separate the compactness argument for a nonzero vector from the almost-everywhere
statement on a compact group. Applying Fubini there requires a representative whose
translates are jointly measurable for the product of the two Borel $\sigma$-algebras.

## Sources

- For the left regular representation setting, Bachir Bekka, Pierre de la Harpe, and
  Alain Valette, *Kazhdan's Property (T)*, New Mathematical Monographs 11, Cambridge
  University Press, 2008, [DOI 10.1017/CBO9780511542749](https://doi.org/10.1017/CBO9780511542749),
  Chapter 1, proof of Theorem 1.1.6 (not read; unverified). The lemma is derived here.

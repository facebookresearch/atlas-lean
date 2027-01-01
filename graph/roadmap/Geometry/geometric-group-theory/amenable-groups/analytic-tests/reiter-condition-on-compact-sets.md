# Reiter's condition on compact sets for an amenable locally compact group

Let $G$ be a locally compact Hausdorff group with regular left [Haar measure](../../../../MeasureTheory/haar-measure/is-haar-measure.md) $\mu$. Suppose that $G$ is amenable: there is a positive linear functional $m$ on the bounded continuous real functions on $G$ with $m(1)=1$ and $m(x\mapsto F(g^{-1}x))=m(F)$ for all $g\in G$ and all such $F$. For $f\in L^1(G,\mu)$ and $g\in G$ let $(\lambda(g)f)(x)=f(g^{-1}x)$ for almost every $x$.

Then for every compact $Q\subseteq G$ and every $\varepsilon>0$ there is a real function $f\in L^1(G,\mu)$ with $f\ge0$ almost everywhere, $\int_Gf\,d\mu=1$ and

$$
\|\lambda(g)f-f\|_1<\varepsilon\qquad\text{for all }g\in Q .
$$

The group need not be $\sigma$-compact.

## Depends on

- [Haar measure](../../../../MeasureTheory/haar-measure/is-haar-measure.md)
- [Bounded continuous functions](../../../../Topology/function-spaces/bounded-continuous-functions/bounded-continuous-functions.md)

## Proof depends on

- [A left-invariant mean on a locally compact group averages to a topologically invariant one](../invariant-means/averaged-invariant-mean-on-a-locally-compact-group.md)
- [Locally Compact Vector Approx](../../../../MeasureTheory/lp-spaces/compact-approximation/locally-compact-vector-approx.md), for the density of the continuous functions with compact support in $L^1(G,\mu)$
- [Continuity and compact support give integrability](../../../../MeasureTheory/integration/bochner-integration-and-integrability/integrability-of-compactly-supported-continuous/continuity-and-compact-support-give-integrabilit.md)
- [Integral modular Character smul inv of has Compact Support](../../../../MeasureTheory/haar-measure/haar-weighted-inversion/integral-modular-character-smul-inv-of-h.md) and [Modular Character Continuity](../../../../MeasureTheory/haar-measure/continuous-modular-character.md), for the substitution $y\mapsto y^{-1}$
- [Strict separation of a point from a closed convex set](../../../../Analysis/banach-spaces/duality-and-weak-topologies/hahn-banach-theorem/strict-separation-of-a-point-from-a-closed-convex-set.md)
- [Passing a continuous linear map through a Bochner integral](../../../../MeasureTheory/integration/bochner-integration-and-integrability/continuous-linear-maps-commute-with-integration/passing-a-continuous-linear-map-through-a-bochne.md)

## Expansion

- Source check: compare with condition $(P_1)$ in Appendix G of the book cited below.

## Related topics

- [Reiter's condition P_p characterizing amenability](reiter-condition-for-amenability.md), for discrete groups, with finite sets in place of compact ones

## Sources

- Bachir Bekka, Pierre de la Harpe and Alain Valette, *Kazhdan's Property (T)*, New Mathematical Monographs 11, Cambridge University Press, 2008, [DOI 10.1017/CBO9780511542749](https://doi.org/10.1017/CBO9780511542749), Appendix G, Theorem G.3.2 (not read; unverified), as background. The proof given with this page is derived here.

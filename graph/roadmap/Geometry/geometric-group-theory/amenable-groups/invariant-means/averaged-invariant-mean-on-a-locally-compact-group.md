# A left-invariant mean on a locally compact group averages to a topologically invariant one

Let $G$ be a locally compact Hausdorff group with regular left [Haar measure](../../../../MeasureTheory/haar-measure/is-haar-measure.md) $\mu$, let $C_c(G)$ be the space of the continuous real functions with compact support, and $C_b(G)$ the one of the [bounded continuous](../../../../Topology/function-spaces/bounded-continuous-functions/bounded-continuous-functions.md) real functions on $G$. For $\varphi\in C_c(G)$ and $F\in C_b(G)$ put

$$
(\varphi*F)(x)=\int_G\varphi(y)\,F(y^{-1}x)\,d\mu(y)\qquad(x\in G),
$$

a function in $C_b(G)$. Suppose that there is a positive linear functional $m$ on $C_b(G)$ with $m(1)=1$ and $m(x\mapsto F(g^{-1}x))=m(F)$ for all $g\in G$ and $F\in C_b(G)$. Then there is a positive linear functional $M$ on $C_b(G)$ with $M(1)=1$ and

$$
M(\varphi*F)=\Bigl(\int_G\varphi\,d\mu\Bigr)M(F)\qquad\text{for all }\varphi\in C_c(G),\ F\in C_b(G).
$$

One can take $M(F)=m(\varphi_0*F)$ for any $\varphi_0\in C_c(G)$ with $\varphi_0\ge0$ and $\int_G\varphi_0\,d\mu=1$; the value does not depend on $\varphi_0$.

## Depends on

- [Haar measure](../../../../MeasureTheory/haar-measure/is-haar-measure.md)
- [Bounded continuous functions](../../../../Topology/function-spaces/bounded-continuous-functions/bounded-continuous-functions.md)

## Proof depends on

- [Urysohn's lemma](../../../../Topology/general-topology/urysohn-lemma.md), on a compact neighbourhood of the unit, for nonnegative functions with small support
- [Continuity and compact support give integrability](../../../../MeasureTheory/integration/bochner-integration-and-integrability/integrability-of-compactly-supported-continuous/continuity-and-compact-support-give-integrabilit.md)
- [Passing a continuous linear map through a Bochner integral](../../../../MeasureTheory/integration/bochner-integration-and-integrability/continuous-linear-maps-commute-with-integration/passing-a-continuous-linear-map-through-a-bochne.md)

## Expansion

- Source check: compare with the topologically invariant means in a textbook on amenable groups, and cite an exact locator.

## Sources

- The statement in this form and its proof are derived here.

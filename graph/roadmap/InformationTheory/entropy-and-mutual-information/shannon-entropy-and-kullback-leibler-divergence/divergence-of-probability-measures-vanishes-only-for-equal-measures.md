# Divergence of probability measures vanishes only for equal measures

Let $P$ and $Q$ be [probability measures](../../../Probability/foundations/probability-measures/is-probability-measure.md) on a [measurable space](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/measurable-space.md) $\Omega$, and let $D(P \lVert Q)$ be their
[relative entropy](kl-div.md).
If $P \ll Q$ and $\log \frac{dP}{dQ}$ is $P$-integrable, then

$$
D(P \lVert Q) = \int_\Omega \log \frac{dP}{dQ}\,dP \ge 0.
$$

For all probability measures $P$ and $Q$ on $\Omega$,

$$
D(P \lVert Q) = 0 \quad\Longleftrightarrow\quad P = Q.
$$

## Depends on

- [Probability measure](../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [σ-algebra](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/measurable-space.md)
- [Relative entropy of measures](kl-div.md)

## Proof depends on

- [Jensen's inequality](../../../MeasureTheory/integration/jensen-s-inequality-for-integrals/jensen-s-inequality/jensen-inequality.md)
- [Almost everywhere](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)

## Expansion

- Prove that if $P \ll Q$ and $\log \frac{dP}{dQ}$ is $P$-integrable, then $\int_\Omega \log \frac{dP}{dQ}\,dP=\int_\Omega \frac{dP}{dQ}\log \frac{dP}{dQ}\,dQ$ (Polyanskiy–Wu, 2025, Lemma 2.5, (2.11) with $R=P$).
- Prove that for $P \ll Q$ and $r = \frac{dP}{dQ}$, equality in [Jensen's inequality](../../../MeasureTheory/integration/jensen-s-inequality-for-integrals/jensen-s-inequality/jensen-inequality.md) applied under $Q$ to the strictly convex function $\varphi(x) = x \log x$ on $[0, \infty)$, with $\varphi(0) = 0$, occurs if and only if $r = 1$ $Q$-[almost everywhere](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md) (used without proof in Polyanskiy–Wu, 2025, proof of Theorem 2.3).

## Related topics

- [Information inequality, equality case, for laws](../finite-information-measures-agreement-with-mathl/kl-div-to-measure-eq-zero-iff.md): the special case of probability mass functions.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, Cambridge University Press, 2025 (author draft), <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>: Section 2.2, Definition 2.1, (2.4), and Theorem 2.3.

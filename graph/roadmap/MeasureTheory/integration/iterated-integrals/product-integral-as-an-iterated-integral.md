# Product integral as an iterated integral

Let $\mu$ and $\nu$ be s-finite measures on measurable spaces $X$ and $Y$. Let $E$ be a real normed vector space and let $f:X\times Y\to E$ be Bochner integrable for the product measure. Then

$$\int_{X\times Y} f\,d(\mu\times\nu)=\int_X\left(\int_Y f(x,y)\,d\nu(y)\right)d\mu(x).$$

Here $\mu\times\nu$ is the product measure on the product σ-algebra of $X\times Y$, defined by $(\mu\times\nu)(A)=\int_X\nu(\{y:(x,y)\in A\})\,d\mu(x)$ for $A$ in that σ-algebra. An exceptional nonintegrable section has totalised Bochner integral zero. Completeness of $E$ is not an assumption in this formulation: when the value space is not complete, the integrals use the zero convention. The statement starts with one integral on a product; it is distinct from interchanging two iterated integrals.

## Sources

- [Mathlib, `MeasureTheory.integral_prod`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/Prod.lean#L439-L448), for the product-measure statement and hypotheses.
- L. Sadun, [*Notes on Differential Forms*](https://arxiv.org/abs/1604.07862v1), chapter 2, §1, pp. 13–14: the real Lebesgue case isolates one coordinate derivative in the half-space proof. This is the local step used in the [differential-geometry roadmap’s §5.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/8cc2f79f60ebc394160c214a3d0abd16c3c0aff9/TauCetiRoadmap/DifferentialGeometry/README.md#L1735-L1740), not a source for the full s-finite generality.

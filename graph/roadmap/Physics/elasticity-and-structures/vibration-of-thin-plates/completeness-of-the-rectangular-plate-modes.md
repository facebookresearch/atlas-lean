# Completeness of the rectangular plate modes

For the simply supported Kirchhoff plate on $R=[0,a]\times[0,b]$ with the parameters of [Sine modes of a simply supported rectangular plate](sine-modes-of-a-simply-supported-rectangular-plate.md), let $S_{mn}$ and $\omega_{mn}$ denote the unit-amplitude sine profiles and their angular frequencies, indexed by positive integers $m,n$.

The two remaining tasks are to show that every normal mode is a finite linear combination of separated solutions with a common frequency (distinct $(m,n)$ can share one, for example when $a=b$), and that the spatial modes form a complete orthogonal system in $L^2([0,a]\times[0,b])$.

## Depends on

- [Kirchhoff plate with four simply supported edges](kirchhoff-plate-with-four-simply-supported-edges.md): classical profiles and edge conditions.
- [Sine modes of a simply supported rectangular plate](sine-modes-of-a-simply-supported-rectangular-plate.md): the indexed family and frequency convention.
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): take $p=2$ with real values and area measure on $R$.

## Proof depends on

- [Testing a function on a rectangle by sine products](testing-a-rectangle-by-sine-products.md)
- [Biharmonic coefficients under simple support](biharmonic-coefficients-under-simple-support.md)
- A continuous function on a closed rectangle that vanishes almost everywhere is identically zero.
- In a Hilbert space, a family whose orthogonal complement is zero has dense linear span.

## Expansion

Check the source for the separated frequencies. Use the product tests for density and the biharmonic coefficient identity to show that only indices with the given frequency contribute. Bound both indices separately, subtract the finite orthogonal projection and pass from almost-everywhere equality to equality of continuous profiles. Keep all pairs with a common frequency. Other supports, Timoshenko beams and shells are outside this problem.

## Sources

- A. W. Leissa, [*Vibration of Plates*](https://ntrs.nasa.gov/citations/19700009156), NASA SP-160 (1969), §4.1, pp. 44–45, (4.18)–(4.20) and Figure 4.3 for the separated family and examples of coincident frequencies on a square only.

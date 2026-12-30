# Completeness of the rectangular plate modes

For the simply supported Kirchhoff plate on $R=[0,a]\times[0,b]$ with the parameters of [Sine modes of a simply supported rectangular plate](sine-modes-of-a-simply-supported-rectangular-plate.md), let $S_{mn}$ and $\omega_{mn}$ denote the unit-amplitude sine profiles and their angular frequencies, indexed by positive integers $m,n$.

The two remaining tasks are to show that every normal mode is a finite linear combination of separated solutions with a common frequency (distinct $(m,n)$ can share one, for example when $a=b$), and that the spatial modes form a complete orthogonal system in $L^2([0,a]\times[0,b])$.

## Depends on

- [Kirchhoff plate with four simply supported edges](kirchhoff-plate-with-four-simply-supported-edges.md): classical profiles and edge conditions.
- [Sine modes of a simply supported rectangular plate](sine-modes-of-a-simply-supported-rectangular-plate.md): the indexed family and frequency convention.
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): take $p=2$ with real values and area measure on $R$.

## Proof depends on

- [The sine Hilbert basis of $L^2([0, 1])$](../../../Analysis/ordinary-differential-equations/boundary-value-problems-and-sturm-theory/green-s-operator-of-the-dirichlet-laplacian-on-0/sine-hilbert-basis.md): one-dimensional completeness in each rescaled variable.
- [Orthonormality of the sine basis on the unit interval](../../../Analysis/ordinary-differential-equations/boundary-value-problems-and-sturm-theory/green-s-operator-of-the-dirichlet-laplacian-on-0/sine-product-integral.md): orthogonality and normalization in one dimension.
- [Product integral as an iterated integral](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/product-integral-as-an-iterated-integral.md): integration of products and partial sine coefficients.
- [Green boundary form for a second-order expression on an interval](../../../Analysis/ordinary-differential-equations/boundary-value-problems-and-sturm-theory/sturm-liouville-dirichlet-problem/formal-adjoints-and-endpoint-conditions/green-boundary-form-for-a-second-order-interval-expression.md): integration by parts along coordinate intervals, with real functions and the second derivative.

## Expansion

Establish orthogonality and density from the two interval sine bases. Justify square integrability of the partial coefficients and control the exceptional sets for all indices. For a classical mode profile $W$, justify differentiating its edge traces tangentially and use the moment conditions to determine the boundary values of $\Delta W$. Derive the sine coefficients of $\Delta^2 W$ by integration along coordinate intervals, accounting for each boundary term. Show that only finitely many index pairs can contribute at a fixed frequency and pass from equality in $L^2$ to equality of continuous profiles. Other supports, Timoshenko beams and shells are outside this problem.

## Sources

- A. W. Leissa, [*Vibration of Plates*](https://ntrs.nasa.gov/citations/19700009156), NASA SP-160 (1969), §4.1, pp. 44–45, (4.18)–(4.20) and Figure 4.3 for the separated family and examples of coincident frequencies on a square only.

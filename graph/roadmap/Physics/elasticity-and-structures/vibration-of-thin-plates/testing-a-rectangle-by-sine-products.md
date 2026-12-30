# Testing a function on a rectangle by sine products

Let $a,b>0$, $R=[0,a]\times[0,b]$ with area measure, and $S_{mn}(x,y)=\sin(m\pi x/a)\sin(n\pi y/b)$ for positive integers $m,n$. These functions are pairwise orthogonal with squared norm $ab/4$ in real $L^2(R)$.

For $f\in L^2(R)$ and each $m\ge1$ the partial coefficient

$$
g_m(y)=\int_0^a f(x,y)\sin(m\pi x/a)\,dx
$$

is defined for almost every $y$ using any measurable representative, and determines an element of $L^2([0,b])$ independent of the representative. It satisfies

$$
\|g_m\|_2^2\le (a/2)\|f\|_2^2,\qquad
\int_0^b g_m(y)\sin(n\pi y/b)\,dy=\int_R f S_{mn}\,dx\,dy.
$$

If the right-hand integral vanishes for every pair, then $f=0$ almost everywhere on $R$.

## Depends on

- [Sine modes of a simply supported rectangular plate](sine-modes-of-a-simply-supported-rectangular-plate.md): the indexed family and frequency convention.
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): take $p=2$ with real values and area measure on $R$.

## Proof depends on

- [The sine Hilbert basis of $L^2([0, 1])$](../../../Analysis/ordinary-differential-equations/boundary-value-problems-and-sturm-theory/green-s-operator-of-the-dirichlet-laplacian-on-0/sine-hilbert-basis.md): one-dimensional completeness in each rescaled variable.
- [Orthonormality of the sine basis on the unit interval](../../../Analysis/ordinary-differential-equations/boundary-value-problems-and-sturm-theory/green-s-operator-of-the-dirichlet-laplacian-on-0/sine-product-integral.md): orthogonality and normalization in one dimension.
- [Product integral as an iterated integral](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/product-integral-as-an-iterated-integral.md): integration of products and partial sine coefficients.
- [Tonelli's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md): almost every slice of $|f|^2$ has finite integral, and the slice integrals integrate to $\|f\|_2^2$.
- The Cauchy–Schwarz inequality for the integral on an interval.

## Expansion

Check the source for the convention on the separated profiles. Use a countable union of exceptional sets to obtain the vanishing of all partial coefficients on the same full-measure set of slices.

## Sources

- A. W. Leissa, *Vibration of Plates*, NASA SP-160 (1969), for the separated modes only.

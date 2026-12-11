# Parallel transport along a surface path

Consider a connected smooth surface $\Sigma\subset\mathbb R^3$ and a path $\gamma:[a,b]\to\Sigma$ made of finitely many smooth regular arcs. Write $p=\gamma(a)$ and $q=\gamma(b)$. Prescribing $w\in T_p\Sigma$ determines exactly one parallel tangent field $W$ on this path, with $W(a)=w$. Transport along $\gamma$ is the endpoint assignment $\iota_\gamma(w)=W(b)\in T_q\Sigma$.

Here smoothness of the surface means that each point has a neighbourhood which becomes a smooth graph in suitable Euclidean coordinates. The field takes one common value at a joint; its ordinary derivative on each smooth arc has zero tangential component.

Source: Petrunin and Zamora Barrera, [Proposition–Definition 16.2, p. 134](https://arxiv.org/pdf/2012.11814v7#page=134), with the finite-arc convention in [§4A, p. 41](https://arxiv.org/pdf/2012.11814v7#page=41).

## Depends on

- [Parallel tangent field along a surface path](parallel-tangent-field.md)
- [Tangent plane of a smooth embedded surface](../tangent-plane-of-an-embedded-surface.md)

## Proof depends on

- [Continuation of solutions of locally Lipschitz ODEs at a finite endpoint](../../../../../Analysis/ordinary-differential-equations/maximal-solutions-and-global-existence/ode-maximal-solution-exit-compact.md)

## Sources

- A. Petrunin and S. Zamora Barrera, *What is differential geometry?: curves and surfaces*, [arXiv:2012.11814v7, Proposition–Definition 16.2, p. 134](https://arxiv.org/pdf/2012.11814v7#page=134). [§1D, p. 13](https://arxiv.org/pdf/2012.11814v7#page=13) gives the regularity convention for smooth arcs, and [§4A, pp. 40–41](https://arxiv.org/pdf/2012.11814v7#page=40) defines piecewise smoothness by finite concatenation; §8B, p. 76, defines a smooth surface. See also the [discussion and proof sketch on p. 135](https://arxiv.org/pdf/2012.11814v7#page=135), which use Exercise 16.1(a), p. 134, and the ODE theorem A.29, p. 183.

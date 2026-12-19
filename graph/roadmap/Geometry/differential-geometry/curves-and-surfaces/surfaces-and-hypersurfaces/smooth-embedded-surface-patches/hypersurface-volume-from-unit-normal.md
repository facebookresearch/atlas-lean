# Hypersurface volume from the unit normal

**Theorem (Sadun, chapter 4, §3, Exercise 2).** Let $n\ge 2$ be an integer and give $\mathbb{R}^n$ its standard coordinates $(x_1,\ldots,x_n)$ and the standard orientation determined by the ordered coordinate basis. Use the determinant convention for the Euclidean volume form $dV=dx_1\wedge\cdots\wedge dx_n$: it takes value $1$ on every positively oriented orthonormal basis.

Let $S\subset\mathbb{R}^n$ be an oriented smooth hypersurface with the metric induced by the Euclidean inner product. At each $p\in S$, identify $T_pS$ with its tangent subspace in $\mathbb{R}^n$. Choose the unit normal $\nu(p)$ so that placing it before a positively oriented basis of $T_pS$ gives a positively oriented basis of $\mathbb{R}^n$. Define the $(n-1)$-form $\omega$ on $S$ by

$$
\omega_p(v_1,\ldots,v_{n-1})=dV_p\bigl(\nu(p),v_1,\ldots,v_{n-1}\bigr),\qquad v_1,\ldots,v_{n-1}\in T_pS.
$$

When $\omega$ is integrable, its oriented integral $\int_S\omega$ equals the unsigned $(n-1)$-dimensional volume of $S$ in the induced metric.

## Depends on

- [Riemannian volume](../../../differentiable-manifolds/riemannian-geometry/riemannian-volume/riemannian-volume.md)

## Sources

- L. Sadun, *Notes on Differential Forms*, 2016, [chapter 4, §3, p. 30, Exercise 2](https://arxiv.org/pdf/1604.07862v1#page=30), for the unit-normal formula; [chapter 4, p. 29](https://arxiv.org/pdf/1604.07862v1#page=29), for the wedge-product normalization; [chapter 1, §6, pp. 10–11](https://arxiv.org/pdf/1604.07862v1#page=10), for integration on oriented manifolds.

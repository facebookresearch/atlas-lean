# Riemannian vector bundles

Let $B$ be a charted space with a model with corners on a real normed space. Let $V\to B$ be a topological real vector bundle with normed model fibre $F$, each fibre $V_x$ carrying a real inner product inducing its norm. Fix $n\in\mathbb N\cup\{\infty,\omega\}$, where $C^\infty$ means smooth and $C^\omega$ analytic.

The bundle is $C^n$ Riemannian if there exists a family $g_x:V_x\times V_x\to\mathbb R$ of continuous bilinear forms such that $x\mapsto(x,g_x)$ is a $C^n$ map into the total space of the bilinear-form bundle, and $g_x(v,w)=\langle v,w\rangle_x$ for every $x$ and all $v,w\in V_x$.

Regularity is tested in the preferred extended charts at each point and its image: the map must be continuous there, and its coordinate expression must be $C^n$ within the source model's range. On a bundle total space, the chart uses the preferred trivialization and base chart at the base point.

## Idea

The inner products are already given on the individual fibres. The extra condition concerns how the pairing changes when the base point moves: in a trivialization it is a family of bilinear forms on one fixed space.

## Statements

- [When fibre inner products vary Cⁿ](regularity-of-fibre-inner-products.md)
- [Pairing Cⁿ maps into the same fibres](regularity-of-the-inner-product.md)

## Background

- [Smooth vector bundles](../../smooth-vector-bundles/README.md)

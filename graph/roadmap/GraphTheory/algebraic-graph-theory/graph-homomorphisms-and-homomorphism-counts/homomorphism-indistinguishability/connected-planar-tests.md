# Connected planar test graphs suffice

For finite simple graphs $G$ and $H$, planar isomorphism is equivalent to $\hom(K,G)=\hom(K,H)$ for every **connected** finite simple planar graph $K$.

## Proof sketch

One direction restricts the test graphs. For the converse, let $K_1,\ldots,K_m$ be the connected components of a finite simple planar graph $K$. Each component is planar. A homomorphism from $K$ to $G$ is exactly a choice of one homomorphism from each $K_i$ to $G$: there are no edges between components. Hence

$$\hom(K,G)=\prod_{i=1}^{m}\hom(K_i,G).$$

The same product counts maps into $H$. Equality on the components gives equality of the products, including the empty product when $K$ has no vertices.

## Depends on

- [Planar isomorphism of graphs](planar-isomorphism.md)
- [Graph homomorphism count](graph-homomorphism-count.md)

## Sources

- L. Mančinska and D. E. Roberson, “Quantum isomorphism is equivalent to equality of homomorphism counts from planar graphs,” [FOCS 2020, pp. 661–672](https://doi.org/10.1109/FOCS46700.2020.00067). See [arXiv:1910.06958v2](https://arxiv.org/abs/1910.06958v2), Lemma 7.10 and its component-product proof.

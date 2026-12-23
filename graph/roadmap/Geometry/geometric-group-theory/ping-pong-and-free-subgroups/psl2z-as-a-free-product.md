# PSL(2, Z) as a free product with specified generators

Let $G=\mathrm{SL}(2,\mathbb Z)$, let $Z(G)$ be its center and write $\overline{g}$ for the class of $g\in G$ in $\mathrm{PSL}(2,\mathbb Z)=G/Z(G)$. Set

$$
S=\begin{pmatrix}0&-1\\1&0\end{pmatrix},\qquad
T=\begin{pmatrix}1&1\\0&1\end{pmatrix}.
$$

There is a group isomorphism

$$
(\mathbb Z/2)\ast(\mathbb Z/3)\longrightarrow \mathrm{PSL}(2,\mathbb Z)
$$

sending the class of $1$ in the first factor to $\overline S$ and the class of $1$ in the second to $\overline{ST}$.

## Background

- [Free product of monoids and groups](../../../GroupTheory/free-groups/free-products/free-product.md)
- [Quotient group by a normal subgroup](../../../GroupTheory/group-basics/quotient-group.md)
- [Generation of SL(2, Z) by S and T](sl2z-generators.md)
- [Ping-pong lemma for free products](ping-pong-lemma-for-free-products.md)

## Sources

- ATLAS, `ModularGroup.exists_mulEquiv_freeProduct_quotient_center` in `MathlibExt.NumberTheory.ModularForms.ModularGroupFreeProduct`, lines 550–561. The ping-pong argument uses the positive and negative irrational reals (lines 185–197 and 355–396).
- Keith Conrad, [*SL₂(ℤ)*](https://kconrad.math.uconn.edu/blurbs/grouptheory/SL(2,Z).pdf), expository notes, PDF of 27 March 2026, Appendix C, pp. 17–19, especially (C.1) and Theorem C.1, for the free product with these generators in the quotient by $\{\pm I\}$.

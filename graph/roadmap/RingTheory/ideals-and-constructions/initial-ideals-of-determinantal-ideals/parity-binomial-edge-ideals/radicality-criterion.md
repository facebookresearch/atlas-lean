# When a parity binomial edge ideal is radical

Let $k$ be any field and let $G=(V,E)$ be a finite simple undirected graph. Introduce two indeterminates $x_i,y_i$ for each vertex $i$. The **parity binomial edge ideal** in $R=k[x_i,y_i:i\in V]$ is

$$
I_G=\bigl(x_i x_j-y_i y_j:\{i,j\}\in E\bigr).
$$

Then

$$
I_G=\sqrt{I_G}\quad\Longleftrightarrow\quad
\operatorname{char}(k)\ne2\ \text{ or }\ G\text{ is bipartite}.
$$

Thus in characteristic two, radicality holds precisely when the vertices can be partitioned into two classes with every edge joining different classes. In every other characteristic no bipartiteness condition is needed. Connectedness is not required: the generators from different connected components use disjoint sets of variables.

## Depends on

- [Field](../../../../Algebra/rings-and-fields/field.md) and [Undergraduate ring theory: a reading guide](../../../commutative-rings/undergraduate-ring-theory-reading-guide.md), §1, for the coefficient field and its characteristic.
- [Finite simple graph](../../../../GraphTheory/planar-graphs-and-minors/graph-minors/fin-graph.md), for the vertices and unordered edges indexing the generators.
- [Radical of an ideal](../../../commutative-rings/products-and-powers-of-ideals/radical-of-ideal.md): radicality means that whenever a positive power of an element lies in $I_G$, the element itself lies in $I_G$.

## Proof depends on

- In characteristic different from two, Theorem 5.5 uses radicality of the saturation by the product of all variables (Proposition 4.2, v3, p. 11), the intersection formula of Proposition 5.4 (pp. 16–17) and induction on the number of vertices.
- [Bipartite graphs are the graphs without odd cycles](../../../../GraphTheory/social-networks/balance-of-signed-graphs/is-bipartite-iff-forall-is-cycle-even.md), for the two cases in characteristic two. See the bipartite case following the proof of Theorem 3.6 (v3, p. 10), and the odd-cycle witness and its nonmembership in $I_G$ in Remark 5.1 (p. 16).

## Expansion

Formalize the radicality statement for $I_G$ in characteristic different from two and the bipartiteness equivalence in characteristic two, distinguishing $I_G$ from its saturation.

## Sources

- T. Kahle, C. Sarmiento and T. Windisch, [*Parity binomial edge ideals*](https://doi.org/10.1007/s10801-015-0657-3), *Journal of Algebraic Combinatorics* **44** (2016), no. 1, 99–117. Locators for [arXiv:1503.00584v3](https://arxiv.org/pdf/1503.00584v3): Definition 1.1 and the combined criterion on p. 2; graph conventions on p. 3; Remark 5.1 on p. 16 and Theorem 5.5 on p. 17. The authors credit Rafael Villarreal with suggesting the definition and asking the radicality question (p. 2); they describe independent work of J. Herzog, A. Macchia, S. Saeedi Madani and V. Welker on the radicality criterion (p. 3).

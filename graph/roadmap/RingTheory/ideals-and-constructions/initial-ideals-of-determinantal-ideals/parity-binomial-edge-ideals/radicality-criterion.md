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

- Outside characteristic two, Kahle–Sarmiento–Windisch use Proposition 5.4 (v3, pp. 16–17). It writes $I_G$ as an intersection of its saturation by the product of all variables and the ideals $I_G+(x_i,y_i)$, one per vertex. Proposition 4.2 (v3, p. 11) supplies radicality of the saturation; setting $x_i=y_i=0$ leaves the ideal for the graph with vertex $i$ deleted. This yields the induction in Theorem 5.5.
- In characteristic two, use [Bipartite graphs are the graphs without odd cycles](../../../../GraphTheory/social-networks/balance-of-signed-graphs/is-bipartite-iff-forall-is-cycle-even.md). For bipartite graphs the authors note radicality after the proof of Theorem 3.6 (v3, p. 10). For a graph with an odd cycle, Lemma 2.4 and the binomial reductions in Remark 5.1 exhibit a polynomial outside $I_G$ whose square lies in $I_G$.

## Expansion

An odd cycle gives the obstruction only in characteristic two. If its consecutive vertices are $i_1,\ldots,i_r,i_1$, the witness in Remark 5.1 is $(x_{i_1}-y_{i_1})\prod_{s=2}^r y_{i_s}$. Its nonmembership, not just the membership of its square, is needed to disprove radicality.

## Sources

- T. Kahle, C. Sarmiento and T. Windisch, [*Parity binomial edge ideals*](https://doi.org/10.1007/s10801-015-0657-3), *Journal of Algebraic Combinatorics* **44** (2016), no. 1, 99–117. Locators for [arXiv:1503.00584v3](https://arxiv.org/pdf/1503.00584v3): Definition 1.1 and the combined criterion on p. 2; graph conventions on p. 3; Remark 5.1 on p. 16 and Theorem 5.5 on p. 17. The authors credit Rafael Villarreal with suggesting the definition and asking the radicality question (p. 2); they describe independent work of J. Herzog, A. Macchia, S. Saeedi Madani and V. Welker on the radicality criterion (p. 3).

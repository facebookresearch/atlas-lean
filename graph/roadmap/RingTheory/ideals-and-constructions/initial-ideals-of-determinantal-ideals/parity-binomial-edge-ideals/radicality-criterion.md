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

Thus in characteristic two, radicality holds precisely when the vertices can be partitioned into two classes with every edge joining different classes. In every other characteristic no bipartiteness condition is needed. Connectedness is not required.

## Depends on

- [Field](../../../../Algebra/rings-and-fields/field.md) and [Characteristic of a field](../../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/characteristic-and-prime-subfield.md), for the coefficient field and its characteristic.
- [Finite simple graph](../../../../GraphTheory/planar-graphs-and-minors/graph-minors/fin-graph.md), for the vertices and unordered edges indexing the generators.
- [Radical of an ideal](../../../commutative-rings/ideals-and-ideal-operations/products-and-powers-of-ideals/radical-of-ideal.md): radicality means that whenever a positive power of an element lies in $I_G$, the element itself lies in $I_G$.

## Proof depends on

- In characteristic different from two, Theorem 5.5 uses radicality of the saturation by the product of all variables (Proposition 4.2, v3, p. 11), the intersection formula of Proposition 5.4 (pp. 16–17) and induction on the number of vertices.
- [Bipartite graphs are the graphs without odd cycles](../../../../GraphTheory/social-networks/balance-of-signed-graphs/is-bipartite-iff-forall-is-cycle-even.md), to split characteristic two into the two cases below, as in Remark 5.1 (v3, p. 16).
- Characteristic two, bipartite graphs: the change of variables of Remark 1.2 (v3, p. 2) carries the binomial edge ideal of $G$ onto $I_G$, and binomial edge ideals are radical over every field, for every graph (Herzog, Hibi, Hreinsdóttir, Kahle and Rauh, *Binomial edge ideals and conditional independence statements*, Adv. Appl. Math. **45** (2010), 317–333, Corollary 2.2; arXiv:0909.4717v2, p. 8 (not read; unverified)).
- Characteristic two, a graph with an odd cycle: Remark 5.1 (v3, p. 16) gives a witness whose square lies in $I_G$ by the walk lemma (Lemma 2.4, with Remark 2.5 for closed walks, v3, pp. 4–5 (not read; unverified)), and shows that the witness is not in $I_G$ by reducing it against the Gröbner basis of Theorem 3.6.

## Expansion

Formalize the radicality statement for $I_G$ in characteristic different from two and the bipartiteness equivalence in characteristic two, distinguishing $I_G$ from its saturation. A good expansion adds pages for:

- the saturation $J_G$ of $I_G$ by the product of all variables, and its radicality when $\operatorname{char}(k)\ne2$ (Proposition 4.2);
- the intersection formula of Proposition 5.4;
- the walk lemma (Lemma 2.4);
- radicality of binomial edge ideals, with the change of variables of Remark 1.2.

A possible route to nonmembership of the odd-cycle witness that avoids Theorem 3.6, not taken from a source: in characteristic two, send every $x_i$ to $1+\epsilon$ and every $y_i$ to $1$ in $k[\epsilon]/(\epsilon^2)$; each generator maps to $(1+\epsilon)^2-1=0$, so an element with nonzero image is not in $I_G$.

## Sources

- T. Kahle, C. Sarmiento and T. Windisch, [*Parity binomial edge ideals*](https://doi.org/10.1007/s10801-015-0657-3), *Journal of Algebraic Combinatorics* **44** (2016), no. 1, 99–117. Locators for [arXiv:1503.00584v3](https://arxiv.org/pdf/1503.00584v3): Definition 1.1 and the combined criterion on p. 2; graph conventions on p. 3; Remark 5.1 on p. 16 and Theorem 5.5 on p. 17. The authors credit Rafael Villarreal with suggesting the definition and asking the radicality question (p. 2); they describe independent work of J. Herzog, A. Macchia, S. Saeedi Madani and V. Welker on the radicality criterion (p. 3).
- J. Herzog, T. Hibi, F. Hreinsdóttir, T. Kahle and J. Rauh, *Binomial edge ideals and conditional independence statements*, *Advances in Applied Mathematics* **45** (2010), 317–333, Corollary 2.2; arXiv:0909.4717v2, p. 8 (not read; unverified).

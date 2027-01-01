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

- [Radicality of the saturation of a parity binomial edge ideal](radicality-after-inverting-the-variables.md), for the component of the intersection obtained by inverting every variable.
- [Recovering a parity binomial edge ideal by vertex deletion](intersection-with-vertex-deletions.md), for induction on the number of vertices. Each vertex deletion preserves bipartiteness.
- [Bipartite graphs and odd cycles](../../../../GraphTheory/social-networks/balance-of-signed-graphs/is-bipartite-iff-forall-is-cycle-even.md), to find a cycle when the graph is not bipartite.
- [A nonzero square-zero class from an odd cycle](a-square-zero-class-from-an-odd-cycle.md), for the obstruction in characteristic two.

## Expansion

Check the two characteristic cases against Remark 5.1 and Theorem 5.5. For an alternative
proof in the bipartite case, compare the variable swap of Remark 1.2 and Corollary 2.2 of
Herzog and coauthors with the two-row case of the
[Gröbner basis for generalized binomial edge ideals](../generalized-binomial-edge-ideals/reduced-lexicographic-groebner-basis.md).

## Sources

- T. Kahle, C. Sarmiento and T. Windisch, [*Parity binomial edge ideals*](https://doi.org/10.1007/s10801-015-0657-3), *Journal of Algebraic Combinatorics* **44** (2016), no. 1, 99–117. Locators for [arXiv:1503.00584v3](https://arxiv.org/pdf/1503.00584v3): Definition 1.1 and the combined criterion on p. 2; graph conventions on p. 3; Remark 5.1 on p. 16 and Theorem 5.5 on p. 17. The authors credit Rafael Villarreal with suggesting the definition and asking the radicality question (p. 2); they describe independent work of J. Herzog, A. Macchia, S. Saeedi Madani and V. Welker on the radicality criterion (p. 3).
- J. Herzog, T. Hibi, F. Hreinsdóttir, T. Kahle and J. Rauh, *Binomial edge ideals and conditional independence statements*, *Advances in Applied Mathematics* **45** (2010), 317–333, Corollary 2.2; arXiv:0909.4717v2, p. 8 (not read; unverified).

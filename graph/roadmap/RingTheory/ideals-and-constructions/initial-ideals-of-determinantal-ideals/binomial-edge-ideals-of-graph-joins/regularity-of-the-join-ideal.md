# Regularity formulas for the binomial edge ideal of a graph join

Let $K$ be a field. Let $G_1$ and $G_2$ be finite simple graphs on disjoint nonempty vertex sets $V_1$ and $V_2$. Assume that at least one of the graphs is not complete. Their **join** $G_1*G_2$ has vertex set $V_1\cup V_2$. It keeps the edges of each factor and adds an edge between every vertex of $V_1$ and every vertex of $V_2$.

Label the vertices in the union. For a graph $H$ on these labels or a subset of them, use the standard graded ring $S_H=K[x_i,y_i:i\in V(H)]$ with all variables of degree one. Its binomial edge ideal is

$$
J_H=(x_i y_j-x_j y_i:\ \{i,j\}\in E(H),\ i<j)\subseteq S_H.
$$

Write $\operatorname{reg}(J)$ for the Castelnuovo–Mumford regularity of the **ideal as a graded module**, not of its quotient ring. For a nonzero ideal this is the largest $j-i$ for which $S_H(-j)$ occurs in homological degree $i$ of its minimal graded free resolution. Use $\operatorname{reg}(0)=-\infty$, so an edgeless factor is allowed.

The join satisfies

$$
\operatorname{reg}(J_{G_1*G_2})=\max\{\operatorname{reg}(J_{G_1}),\operatorname{reg}(J_{G_2}),3\}.
$$

Fix any monomial term order $\prec$ on $S_{G_1*G_2}$, and let $\prec_i$ be its restriction to the monomials of $S_{G_i}$. The formula for this order uses the initial ideals on both sides:

$$
\operatorname{reg}(\operatorname{in}_{\prec} J_{G_1*G_2})=
\max\{\operatorname{reg}(\operatorname{in}_{\prec_1} J_{G_1}),\operatorname{reg}(\operatorname{in}_{\prec_2} J_{G_2}),3\}.
$$

## Depends on

- [Field](../../../../Algebra/rings-and-fields/field.md) supplies the coefficient field $K$, [Finite simple graph](../../../../GraphTheory/planar-graphs-and-minors/graph-minors/fin-graph.md) supplies the vertex and edge sets, [Complete graph as a finite graph](../../../../GraphTheory/planar-graphs-and-minors/graph-minors/clique-fin-graph.md) specifies the excluded case in which both factors are complete, and [Ideal of 2-minors of a matrix](../two-minors-ideal.md) gives the minors selected by the edges of $H$.
- [Monomial order](../../gr-bner-bases/monomial-order.md) and [Initial ideal for a monomial order](../initial-ideal.md), for the order on the combined ring and its restrictions to the factor rings.
- [Minimal Resolution](../../../syzygies-and-resolutions/graded-minimal-resolutions-and-betti-numbers/minimal-resolution.md) and [Betti](../../../syzygies-and-resolutions/graded-minimal-resolutions-and-betti-numbers/betti.md) give the minimal graded free resolution and its graded shifts used to define ideal regularity, and [Graded Betti numbers do not depend on the minimal resolution](../../../syzygies-and-resolutions/betti-eq.md) makes these shifts independent of the chosen resolution. The zero-ideal convention is the one specified by Saeedi Madani and Kiani (v1, p. 8).

## Proof depends on

- Proposition 2.2 (v1, p. 4) describes the cut sets for joins of disconnected graphs. The proof of Theorem 2.1(a) (pp. 5–6) uses the resulting ideal decomposition, regularity bounds in short exact sequences, and the induced-subgraph comparison of Proposition 2.6.
- For initial ideals, Lemmas 2.3–2.4 (v1, p. 4) concern adjoining vertex variables and taking initial ideals of sums and intersections. Theorem 2.5 and the restriction to each factor's subring are used in the proof of part (b) (pp. 6–7).

## Expansion

Formalize both parts of Theorem 2.1 for ideal modules, using the restrictions of a single term order in part (b).

## Sources

- Sara Saeedi Madani and Dariush Kiani, [*Binomial edge ideals of regularity 3*](https://doi.org/10.1016/j.jalgebra.2018.08.027), *Journal of Algebra* **515** (2018), 157–172. Locators for [arXiv:1706.09002v1](https://arxiv.org/pdf/1706.09002v1): binomial edge ideal, p. 1; join and Theorem 2.1(a)–(b), p. 3; proof, pp. 5–7; regularity of the zero ideal, p. 8.

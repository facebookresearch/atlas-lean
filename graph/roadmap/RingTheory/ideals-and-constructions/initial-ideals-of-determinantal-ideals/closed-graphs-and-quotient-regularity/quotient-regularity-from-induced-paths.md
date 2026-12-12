# Quotient regularity from induced paths in a closed graph

Let $K$ be any field and $G$ a finite simple graph without isolated vertices. Label its vertices $1,\ldots,n$ with a **closed labeling**: at each vertex, its neighbors with larger labels form a clique, and its neighbors with smaller labels form a clique. In the standard graded polynomial ring $S=K[x_1,\ldots,x_n,y_1,\ldots,y_n]$, with every variable of degree one, take the binomial edge ideal

$$
J_G=(x_i y_j-x_j y_i:\ i<j,\ \{i,j\}\in E(G)).
$$

Use the lexicographic monomial order with $x_1>\cdots>x_n>y_1>\cdots>y_n$, and write $\operatorname{in}_{\rm lex}(J_G)$ for the initial ideal in this order. For each connected component $G_i$ of $G$, let $\ell_i$ be the greatest number of **edges** in an induced path of $G_i$: among the vertices of the path there are no edges other than those joining successive vertices.

If $G$ has $r$ connected components, then

$$
\operatorname{reg}(S/J_G)=\operatorname{reg}\bigl(S/\operatorname{in}_{\rm lex}(J_G)\bigr)=\sum_{i=1}^{r}\ell_i.
$$

Here $\operatorname{reg}(M)$ is the Castelnuovo–Mumford regularity of the graded $S$-module $M$: the largest $j-i$ for which the minimal graded free resolution of $M$ has a summand $S(-j)$ in homological degree $i$. Both modules in the formula are **quotients**, not the defining ideals.

## Depends on

- [Ideal of 2-minors of a matrix](../two-minors-ideal.md), for the minors selected by the edges, and [Initial ideal for a monomial order](../initial-ideal.md), for the specified lexicographic order.
- [Graded Betti numbers do not depend on the minimal resolution](../../../syzygies-and-resolutions/betti-eq.md), for the graded shifts defining regularity.
- [Largest Induced Path Size](../../../../Combinatorics/not-yet-classified/well-totally-dominated-p5-free/largest-induced-path-size.md) counts vertices; on a nonempty component the edge length used here is one less than that vertex count.

## Proof depends on

- Matsuda and Murai's induced-path lower bound for a connected graph, and the regularity comparison with an initial ideal, as cited in the proof of Theorem 2.2 (v1, p. 5).
- Ene and Zarojanu, §1.1, Lemma 2.3, Corollary 2.4 and Proposition 2.5 (v1, pp. 2–5): the bipartite graph of the initial ideal, its weak chordality, Woodroofe's induced-matching formula for a weakly chordal graph, and the matching interpretation of the longest induced path.
- Additivity of quotient regularity for components in disjoint variable sets (proof of Theorem 2.2, v1, p. 5).

## Expansion

Formalize Theorem 2.2 for a fixed closed labeling, using edge lengths in the component sum and the standard grading for both quotients.

## Sources

- Viviana Ene and Andrei Zarojanu, [*On the regularity of binomial edge ideals*](https://doi.org/10.1002/mana.201300186), *Mathematische Nachrichten* **288** (2015), no. 1, 19–24. Locators for [arXiv:1307.2141v1](https://arxiv.org/pdf/1307.2141v1): closed labeling and term order, introduction and §1.1, pp. 1–2; Theorem 2.2, p. 3; proof, p. 5. The authors recall the lower bound of Matsuda and Murai and the weakly chordal graph result of Woodroofe.

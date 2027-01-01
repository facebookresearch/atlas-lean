# An $A,Y$-minimal admissible model of $\mathcal T_{\mathfrak P}^-$ yields a tiled grid

Let $\mathfrak P = (\mathfrak T, H, V)$ be a [finite rectangle tiling](../finite-rectangle-tiling-problem.md) instance with $\mathfrak T = \{T_1, \dots, T_p\}$, $\mathcal T_{\mathfrak P}^-$ its [grid TBox without lower- and left-border axioms](bblw-grid-tbox-and-defects.md), $\Sigma_g$ the signature of its [grid TBox](../grid-tbox-of-a-tiling-problem.md), and $\mathcal A$ a $\Sigma_g$-[ABox](../aboxes-under-the-standard-name-assumption.md) that is consistent w.r.t. $\mathcal T_{\mathfrak P}^-$ and satisfies $\mathcal T_{\mathfrak P}^-, \mathcal A \models \exists v\, A(v)$ (for the Boolean [conjunctive query](../positive-existential-and-conjunctive-queries.md) $\exists v\, A(v)$ under [certain-answer semantics](../certain-answers-over-a-tbox-and-an-abox.md)). Call a [model](../tboxes-of-alc-alci-alcf-and-alcfi.md) $\mathcal I$ of $\mathcal T_{\mathfrak P}^-$ and $\mathcal A$ *admissible* if $\Delta^{\mathcal I} = \mathsf{Ind}(\mathcal A)$, $a \notin I_r^{\mathcal I}$ for every $r \in \{x, y\}$ and every $r$-defect $a \in \mathsf{Ind}(\mathcal A)$, $a \notin C^{\mathcal I}$ for every cl-defect $a \in \mathsf{Ind}(\mathcal A)$, $(a, a') \in r^{\mathcal I}$ implies $r(a, a') \in \mathcal A$ for all $a, a' \in \mathsf{Ind}(\mathcal A)$ and every role name $r \in \mathsf{N_R}$, and $a \in T_h^{\mathcal I}$ implies $T_h(a) \in \mathcal A$ for all $a \in \mathsf{Ind}(\mathcal A)$ and every $h \in \{1, \dots, p\}$. Let $\mathcal I$ be an admissible model that is *$A, Y$-minimal*: no admissible model $\mathcal J$ has $A^{\mathcal J} \subseteq A^{\mathcal I}$ and $Y^{\mathcal J} \subseteq Y^{\mathcal I}$ with at least one inclusion proper.

If $a_A \in A^{\mathcal I}$, then there exist integers $n, m \ge 0$, a subset $\mathcal G \subseteq \mathcal A$ and elements $a_{i, j} \in \mathsf{Ind}(\mathcal A)$ for $0 \le i \le n$ and $0 \le j \le m$ with $\mathsf{Ind}(\mathcal G) = \{a_{i, j} \mid 0 \le i \le n,\ 0 \le j \le m\}$ such that:

1. $a_{0, 0} = a_A$, $a_{0, 0} \in T_{\mathsf{init}}^{\mathcal I}$ and $T_{\mathsf{final}}(a_{n, m}) \in \mathcal G$;
2. for all $0 \le i, i' \le n$ and $0 \le j, j' \le m$, $x(a_{i, j}, a_{i', j'}) \in \mathcal G$ if and only if $i' = i + 1$ and $j = j'$, and $y(a_{i, j}, a_{i', j'}) \in \mathcal G$ if and only if $i = i'$ and $j' = j + 1$;
3. for all $0 \le i \le n$ and $0 \le j \le m$, $a_{i, j} \in R^{\mathcal I}$ implies $i = n$, $a_{i, j} \in U^{\mathcal I}$ implies $j = m$, and $a_{i, j} \in Y^{\mathcal I}$;
4. for all $0 \le i \le n$ and $0 \le j \le m$, there is a unique tile type $T_{i, j} \in \mathfrak T$ with $a_{i, j} \in T_{i, j}^{\mathcal I}$, and $(T_{i, j}, T_{i + 1, j}) \in H$ for all $0 \le i < n$ and $0 \le j \le m$, and $(T_{i, j}, T_{i, j + 1}) \in V$ for all $0 \le i \le n$ and $0 \le j < m$.

## Remarks

The source's claims beyond the statement above. The printed source defines its TBox using role names $x^-$ and $y^-$ and indexes all three grid-propagation CIs over triples $(T_i, T_j, T_\ell)$ with both $(T_i, T_j) \in H$ and $(T_i, T_\ell) \in V$ (Section 4, p. 19; Appendix B, pp. 46–48); this page states the lemma for the adapted TBox $\mathcal T_{\mathfrak P}^-$ of [The grid TBox without lower- and left-border axioms, and ABox defects](bblw-grid-tbox-and-defects.md), whose upper- and right-border propagation CIs range over horizontal pairs $(T_i, T_j) \in H$ and vertical pairs $(T_i, T_\ell) \in V$ respectively.

## Depends on

- [The finite rectangle tiling problem](../finite-rectangle-tiling-problem.md)
- [The grid TBox of a finite rectangle tiling problem](../grid-tbox-of-a-tiling-problem.md)
- [ABoxes and their models under the standard name assumption](../aboxes-under-the-standard-name-assumption.md)
- [TBoxes of ALC, ALCI, ALCF and ALCFI](../tboxes-of-alc-alci-alcf-and-alcfi.md)
- [Positive existential and conjunctive queries over concept and role names](../positive-existential-and-conjunctive-queries.md)
- [Certain answers to a query over a TBox and an ABox](../certain-answers-over-a-tbox-and-an-abox.md)
- [The grid TBox without lower- and left-border axioms, and ABox defects](bblw-grid-tbox-and-defects.md)

## Proof depends on

None.

## Sources

- F. Baader, M. Bienvenu, C. Lutz and F. Wolter, "Query and predicate emptiness in ontology-based data access", *Journal of Artificial Intelligence Research* 56, pp. 1–59, 2016, doi:10.1613/jair.4866, [journal PDF](https://jair.org/index.php/jair/article/download/11005/26164): Appendix B, Claims 2 and 3 and the grid construction in the proof of Lemma 20, pp. 46–48.

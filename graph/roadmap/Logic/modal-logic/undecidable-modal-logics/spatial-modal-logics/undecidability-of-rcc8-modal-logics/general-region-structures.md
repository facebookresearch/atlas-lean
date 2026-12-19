# General region structures

A *general region structure* is a relational structure $\mathfrak{R} = \langle W, \mathrm{dc}^{\mathfrak{R}}, \mathrm{ec}^{\mathfrak{R}}, \mathrm{po}^{\mathfrak{R}}, \mathrm{eq}^{\mathfrak{R}}, \mathrm{tpp}^{\mathfrak{R}}, \mathrm{ntpp}^{\mathfrak{R}}, \mathrm{tppi}^{\mathfrak{R}}, \mathrm{ntppi}^{\mathfrak{R}} \rangle$ in which $W$ is a nonempty set and the eight relations are binary relations on $W$ with the following properties.

- They are mutually disjoint, $\mathrm{r}^{\mathfrak{R}} \cap \mathrm{q}^{\mathfrak{R}} = \varnothing$ for distinct names $\mathrm{r}$ and $\mathrm{q}$, and jointly exhaustive: their union is $W \times W$.
- $\mathrm{eq}^{\mathfrak{R}}$ is the identity relation on $W$; $\mathrm{dc}^{\mathfrak{R}}$, $\mathrm{ec}^{\mathfrak{R}}$ and $\mathrm{po}^{\mathfrak{R}}$ are symmetric; and $\mathrm{tppi}^{\mathfrak{R}}$ and $\mathrm{ntppi}^{\mathfrak{R}}$ are the inverse relations of $\mathrm{tpp}^{\mathfrak{R}}$ and $\mathrm{ntpp}^{\mathfrak{R}}$.
- The composition table below holds: whenever $(x, y) \in \mathrm{r}_1^{\mathfrak{R}}$ and $(y, z) \in \mathrm{r}_2^{\mathfrak{R}}$, then $(x, z) \in \mathrm{q}^{\mathfrak{R}}$ for some relation $\mathrm{q}$ listed in row $\mathrm{r}_1$ and column $\mathrm{r}_2$, where $*$ lists all eight relations.

| $\mathrm{r}_1 \backslash \mathrm{r}_2$ | dc | ec | tpp | tppi | po | ntpp | ntppi |
| --- | --- | --- | --- | --- | --- | --- | --- |
| dc | $*$ | dc, ec, po, tpp, ntpp | dc, ec, po, tpp, ntpp | dc | dc, ec, po, tpp, ntpp | dc, ec, po, tpp, ntpp | dc |
| ec | dc, ec, po, tppi, ntppi | dc, ec, po, tpp, tppi, eq | ec, po, tpp, ntpp | dc, ec | dc, ec, po, tpp, ntpp | po, tpp, ntpp | dc |
| tpp | dc | dc, ec | tpp, ntpp | dc, ec, po, tpp, tppi, eq | dc, ec, po, tpp, ntpp | ntpp | dc, ec, po, tppi, ntppi |
| tppi | dc, ec, po, tppi, ntppi | ec, po, tppi, ntppi | po, eq, tpp, tppi | tppi, ntppi | po, tppi, ntppi | po, tpp, ntpp | ntppi |
| po | dc, ec, po, tppi, ntppi | dc, ec, po, tppi, ntppi | po, tpp, ntpp | dc, ec, po, tppi, ntppi | $*$ | po, tpp, ntpp | dc, ec, po, tppi, ntppi |
| ntpp | dc | dc | ntpp | dc, ec, po, tpp, ntpp | dc, ec, po, tpp, ntpp | ntpp | $*$ |
| ntppi | dc, ec, po, tppi, ntppi | po, tppi, ntppi | po, tppi, ntppi | ntppi | po, tppi, ntppi | po, tppi, tpp, ntpp, ntppi, eq | ntppi |

$\mathcal{RS}$ is the class consisting of every general region structure.

Following the source, *region structure* means either a general region structure or a [concrete region structure](../modal-logics-of-topological-relations.md) $\mathfrak{R}(\mathfrak{T}, W)$. A *region model* on a region structure $\mathfrak{R}$ with set of regions $W$ interprets each variable $p_i$ of $\mathcal{L}_{\mathrm{RCC8}}$ as a subset of $W$. Truth of a formula at a region, validity in a class $\mathcal{S}$ of region structures and the logic $L_{\mathrm{RCC8}}(\mathcal{S})$, the set of formulas valid in $\mathcal{S}$, are defined by the clauses on the page on [modal logics of topological relations](../modal-logics-of-topological-relations.md), with $[\mathrm{r}]$ read along $\mathrm{r}^{\mathfrak{R}}$. When a formula $\varphi$ is true at some region of a region model $\mathfrak{M}$, it is *satisfiable* in $\mathfrak{M}$.

## Remarks

The definition, the composition table (the source's Figure 2, p. 6) and the class $\mathcal{RS}$ are those of the source (pp. 5–6), which states each entry of the table as a valid first-order sentence and afterwards says *region structure* for both general and concrete ones unless the distinction matters (p. 5). Region models, validity and the logic of a class, and satisfiability are those of pp. 7, 9 and 13.

## Depends on

- [Modal logics of topological relations](../modal-logics-of-topological-relations.md)

## Sources

- C. Lutz and F. Wolter, "Modal logics of topological relations", *Logical Methods in Computer Science* 2(2), Paper 5, pp. 1–41, 2006, doi:10.2168/LMCS-2(2:5)2006; read as [arXiv:cs/0605064v2](https://arxiv.org/abs/cs/0605064v2), the journal's typeset article with its page numbers: Section 2, pp. 5–6 (general region structures, the composition table of Figure 2, and the class $\mathcal{RS}$), Section 3, p. 7 (region models), Section 4, p. 9 (validity and the logic of a class), and Section 5, p. 13 (satisfiability).

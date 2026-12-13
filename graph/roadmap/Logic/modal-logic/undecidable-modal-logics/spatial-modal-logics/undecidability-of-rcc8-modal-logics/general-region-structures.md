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

$\mathcal{RS}$ is the class of all general region structures.

Following the source, a *region structure* is a general region structure or a [concrete region structure](../modal-logics-of-topological-relations.md) $\mathfrak{R}(\mathfrak{T}, W)$. A *region model* on a region structure $\mathfrak{R}$ with set of regions $W$ interprets each variable $p_i$ of $\mathcal{L}_{\mathrm{RCC8}}$ as a subset of $W$. Truth of a formula at a region, validity in a class $\mathcal{S}$ of region structures and the logic $L_{\mathrm{RCC8}}(\mathcal{S})$, the set of formulas valid in $\mathcal{S}$, are defined by the clauses on the page on [modal logics of topological relations](../modal-logics-of-topological-relations.md), with $[\mathrm{r}]$ read along $\mathrm{r}^{\mathfrak{R}}$. A formula $\varphi$ is *satisfiable* in a region model $\mathfrak{M}$ when $\varphi$ is true at some region of $\mathfrak{M}$.

## Remarks

The source defines: "We call a relational structure $\mathfrak{R} = \langle W, \mathrm{dc}^{\mathfrak{R}}, \mathrm{ec}^{\mathfrak{R}}, \mathrm{po}^{\mathfrak{R}}, \mathrm{eq}^{\mathfrak{R}}, \mathrm{tpp}^{\mathfrak{R}}, \mathrm{ntpp}^{\mathfrak{R}}, \mathrm{tppi}^{\mathfrak{R}}, \mathrm{ntppi}^{\mathfrak{R}} \rangle$ a general region structure if $W$ is a non-empty set and the $\mathrm{r}^{\mathfrak{R}}$ are binary relations on $W$ that are mutually disjoint (i.e., $\mathrm{r}^{\mathfrak{R}} \cap \mathrm{q}^{\mathfrak{R}} = \emptyset$, for $\mathrm{r} \neq \mathrm{q}$), jointly exhaustive (i.e., the union of all $\mathrm{r}^{\mathfrak{R}}$ is $W \times W$)" and "the rules of the composition table (Figure 2) are satisfied in the sense that, for any entry $\mathsf{q}_1, \dots, \mathsf{q}_k$ in row $\mathsf{r}_1$ and column $\mathsf{r}_2$, the first-order sentence $\forall x \forall y \forall z ((\mathsf{r}_1(x, y) \wedge \mathsf{r}_2(y, z)) \rightarrow (\mathsf{q}_1(x, z) \vee \cdots \vee \mathsf{q}_k(x, z))$ is valid ($*$ is the disjunction over all eight relations)." (p. 5); the table above is its Figure 2 (p. 6). It continues: "In what follows, we will thus often only speak of region structures and only distinguish between general and concrete region structures when necessary." (p. 5), and "$\mathcal{RS}$ is the class of all general region structures" (p. 6). On models: "A region model $\mathfrak{M} = \langle \mathfrak{R}, p_1^{\mathfrak{M}}, p_2^{\mathfrak{M}}, \dots \rangle$ for $\mathcal{L}_{\mathsf{RCC8}}$ consists of a region structure $\mathfrak{R} = \langle W, \mathsf{dc}^{\mathfrak{R}}, \mathsf{ec}^{\mathfrak{R}}, \dots \rangle$ and the interpretation $p_i^{\mathfrak{M}}$ of the variables $p_i$ of $\mathcal{L}_{\mathsf{RCC8}}$ as subsets of $W$." (p. 7); "Let $\mathcal{S}$ be a class of region structures. An $\mathcal{L}_{\mathsf{RCC8}}$ formula $\varphi$ is valid in $\mathcal{S}$ if it is true in all regions of all models based on region structures from $\mathcal{S}$." (p. 9); and "As usual, a formula $\varphi$ is called satisfiable in a region model $\mathfrak{M} = \langle W, \mathsf{dc}, \mathsf{ec}, \dots, p_1^{\mathfrak{M}}, p_2^{\mathfrak{M}}, \dots \rangle$ if there is an $s \in W$ with $\mathfrak{M}, s \models \varphi$." (p. 13).

## Depends on

- [Modal logics of topological relations](../modal-logics-of-topological-relations.md)

## Sources

- C. Lutz and F. Wolter, "Modal logics of topological relations", *Logical Methods in Computer Science* 2(2), Paper 5, pp. 1–41, 2006, doi:10.2168/LMCS-2(2:5)2006; read as [arXiv:cs/0605064v2](https://arxiv.org/abs/cs/0605064v2), the journal's typeset article with its page numbers: Section 2, pp. 5–6 (general region structures, the composition table of Figure 2, and the class $\mathcal{RS}$), Section 3, p. 7 (region models), Section 4, p. 9 (validity and the logic of a class), and Section 5, p. 13 (satisfiability).

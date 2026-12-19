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

Following the source, *region structure* means either a general region structure or a [concrete region structure](../modal-logics-of-topological-relations.md) $\mathfrak{R}(\mathfrak{T}, W)$. The modal language $\mathcal{L}_{\mathrm{RCC8}}$ extends propositional logic with countably many variables $p_1, p_2, \dots$ and the Boolean connectives $\neg$ and $\wedge$ by one unary modal operator $[\mathrm{r}]$ for each of the eight RCC8 relations $\mathrm{r} \in \{\mathrm{dc}, \mathrm{ec}, \mathrm{po}, \mathrm{eq}, \mathrm{tpp}, \mathrm{ntpp}, \mathrm{tppi}, \mathrm{ntppi}\}$, with the usual abbreviations $\varphi \to \psi$ for $\neg\varphi \vee \psi$ and $\langle \mathrm{r} \rangle\varphi$ for $\neg[\mathrm{r}]\neg\varphi$. A *region model* $\mathfrak{M} = \langle \mathfrak{R}, p_1^{\mathfrak{M}}, p_2^{\mathfrak{M}}, \dots \rangle$ on a general region structure $\mathfrak{R}$ with set of regions $W$ pairs the eight-relation [Kripke frame](../../../kripke-semantics/kripke-model.md) $\mathfrak{R}$ with an interpretation $p_i^{\mathfrak{M}} \subseteq W$ of each variable $p_i$. Truth of a formula $\varphi$ at a region $s \in W$ in $\mathfrak{M}$ (written $\mathfrak{M}, s \models \varphi$) is defined inductively using the eight relations $\mathrm{r}^{\mathfrak{R}}$ of $\mathfrak{R}$: (1) if $\varphi$ is a propositional variable $p_i$, then $\mathfrak{M}, s \models p_i$ iff $s \in p_i^{\mathfrak{M}}$; (2) $\mathfrak{M}, s \models \neg\varphi$ iff $\mathfrak{M}, s \not\models \varphi$; (3) $\mathfrak{M}, s \models \varphi_1 \wedge \varphi_2$ iff $\mathfrak{M}, s \models \varphi_1$ and $\mathfrak{M}, s \models \varphi_2$; and (4) $\mathfrak{M}, s \models [\mathrm{r}]\varphi$ iff for all $t \in W$, $(s, t) \in \mathrm{r}^{\mathfrak{R}}$ implies $\mathfrak{M}, t \models \varphi$. For a class $\mathcal{S} \subseteq \mathcal{RS}$ of general region structures, a formula $\varphi$ is *valid in* $\mathcal{S}$ if it is true at every region of every region model based on a structure in $\mathcal{S}$, and the *logic* $L_{\mathrm{RCC8}}(\mathcal{S})$ is the set of all $\mathcal{L}_{\mathrm{RCC8}}$-formulas valid in $\mathcal{S}$. A formula $\varphi$ is *satisfiable* in a region model $\mathfrak{M}$ if there exists $s \in W$ with $\mathfrak{M}, s \models \varphi$.

## Remarks

The definition, the composition table (the source's Figure 2, p. 6) and the class $\mathcal{RS}$ are those of the source (pp. 5–6), which states each entry of the table as a valid first-order sentence and afterwards says *region structure* for both general and concrete ones unless the distinction matters (p. 5). Region models, validity and the logic of a class, and satisfiability are those of pp. 7, 9 and 13.

## Depends on

- [Kripke model](../../../kripke-semantics/kripke-model.md)
- [Modal logics of topological relations](../modal-logics-of-topological-relations.md)

## Sources

- C. Lutz and F. Wolter, "Modal logics of topological relations", *Logical Methods in Computer Science* 2(2), Paper 5, pp. 1–41, 2006, doi:10.2168/LMCS-2(2:5)2006; read as [arXiv:cs/0605064v2](https://arxiv.org/abs/cs/0605064v2), the journal's typeset article with its page numbers: Section 2, pp. 5–6 (general region structures, the composition table of Figure 2, and the class $\mathcal{RS}$), Section 3, p. 7 (region models), Section 4, p. 9 (validity and the logic of a class), and Section 5, p. 13 (satisfiability).

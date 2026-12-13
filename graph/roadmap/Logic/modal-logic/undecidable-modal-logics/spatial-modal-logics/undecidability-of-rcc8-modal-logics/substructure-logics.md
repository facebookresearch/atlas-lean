# Logics of substructures of region structures

Let $\mathfrak{R}$ be a [region structure](general-region-structures.md) with set of regions $W$. The page assumes that a *substructure* of $\mathfrak{R}$ is the structure on a nonempty subset $W' \subseteq W$ whose eight relations are those of $\mathfrak{R}$ restricted to $W'$. For a class $\mathcal{S}$ of region structures, $L^{\mathsf{S}}_{\mathrm{RCC8}}(\mathcal{S})$ is the logic of the class of all substructures of structures in $\mathcal{S}$: the set of formulas of $\mathcal{L}_{\mathrm{RCC8}}$ that are true at every region of every region model on a substructure of a member of $\mathcal{S}$.

## Remarks

The source defines: "given a class $\mathcal{S}$ of region structures, we use $L^{\mathsf{S}}_{\mathsf{RCC8}}(\mathcal{S})$ to denote the logic determined by the class of all substructures of structures in $\mathcal{S}$." (p. 11), and describes substructures as region structures that keep only some regions: "for example, we may admit region structures in which only some, but not all hyper-rectangles of $\mathbb{R}^n$ are regions." (p. 2). It does not define a substructure; the page adds the induced substructures as its reading.

The source's claims beyond the statement above. "Note that the class $\mathcal{RS}$ is closed under substructures by definition, and thus we have $L_{\mathsf{RCC8}}(\mathcal{RS}) = L^{\mathsf{S}}_{\mathsf{RCC8}}(\mathcal{RS})$." (p. 11).

## Depends on

- [General region structures](general-region-structures.md)
- [Modal logics of topological relations](../modal-logics-of-topological-relations.md)

## Sources

- C. Lutz and F. Wolter, "Modal logics of topological relations", *Logical Methods in Computer Science* 2(2), Paper 5, pp. 1–41, 2006, doi:10.2168/LMCS-2(2:5)2006; read as [arXiv:cs/0605064v2](https://arxiv.org/abs/cs/0605064v2), the journal's typeset article with its page numbers: Section 1, p. 2 (substructures), and Section 4, p. 11 (the substructure logics and the closure of $\mathcal{RS}$ under substructures).

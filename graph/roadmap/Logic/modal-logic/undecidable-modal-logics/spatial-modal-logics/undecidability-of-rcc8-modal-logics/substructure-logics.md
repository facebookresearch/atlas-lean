# Logics of substructures of region structures

Let $\mathfrak{R}$ be a [region structure](general-region-structures.md) with set of regions $W$. The page assumes that a *substructure* of $\mathfrak{R}$ is the structure on a nonempty subset $W' \subseteq W$ whose eight relations are those of $\mathfrak{R}$ restricted to $W'$. For a class $\mathcal{S}$ of region structures, $L^{\mathsf{S}}_{\mathrm{RCC8}}(\mathcal{S})$ is the logic of the class of the substructures of members of $\mathcal{S}$: the set of formulas of $\mathcal{L}_{\mathrm{RCC8}}$ that are true at every region of every region model on a substructure of a member of $\mathcal{S}$.

## Remarks

The page states the source's definition of $L^{\mathsf{S}}_{\mathsf{RCC8}}(\mathcal{S})$ (p. 11). The source describes substructures only by example, as region structures that keep some of the regions, such as structures in which only part of the hyper-rectangles of $\mathbb{R}^n$ serve as regions (p. 2), and does not define them; the page adds the induced substructures as its reading.

The source's claims beyond the statement above. Every substructure of a general region structure is again one, as the source notes, so the two logics of $\mathcal{RS}$ coincide: $L_{\mathsf{RCC8}}(\mathcal{RS}) = L^{\mathsf{S}}_{\mathsf{RCC8}}(\mathcal{RS})$ (p. 11).

## Depends on

- [General region structures](general-region-structures.md)
- [Modal logics of topological relations](../modal-logics-of-topological-relations.md)

## Sources

- C. Lutz and F. Wolter, "Modal logics of topological relations", *Logical Methods in Computer Science* 2(2), Paper 5, pp. 1–41, 2006, doi:10.2168/LMCS-2(2:5)2006; read as [arXiv:cs/0605064v2](https://arxiv.org/abs/cs/0605064v2), the journal's typeset article with its page numbers: Section 1, p. 2 (substructures), and Section 4, p. 11 (the substructure logics and the closure of $\mathcal{RS}$ under substructures).

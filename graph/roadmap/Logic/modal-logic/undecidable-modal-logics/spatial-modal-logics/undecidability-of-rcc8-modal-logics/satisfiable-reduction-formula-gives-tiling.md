# A satisfiable reduction formula gives a tiling of the quadrant

Let $\mathcal{D} = (T, H, V)$ be a domino system and $\varphi_{\mathcal{D}}$ its [reduction formula](domino-reduction-formula.md). If $\varphi_{\mathcal{D}}$ is satisfiable in some region model, on a general or a concrete [region structure](general-region-structures.md), then $\mathcal{D}$ has a solution of the [quadrant tiling problem](../../../../../TheoryOfComputation/undecidable-problems/wang-tiles/quadrant-tiling/quadrant-tiling-problem.md): a map $\tau : \mathbb{N} \times \mathbb{N} \to T$ with $(\tau(x, y), \tau(x + 1, y)) \in H$ and $(\tau(x, y), \tau(x, y + 1)) \in V$ for all $x, y \in \mathbb{N}$.

## Remarks

The source states: "Lemma 8. If the formula $\varphi_{\mathcal{D}}$ is satisfiable, then the domino system $\mathcal{D}$ has a solution." and "Observe that this lemma does not assume anything about the involved region model." (p. 16), and defines a solution: "We say that $\mathcal{D}$ tiles the first quadrant of the plane iff there exists a mapping $\tau : \mathbb{N}^2 \to T$ such that, for all $(x, y) \in \mathbb{N}^2$:", followed by the items "if $\tau(x, y) = t$ and $\tau(x + 1, y) = t'$, then $(t, t') \in H$" and "if $\tau(x, y) = t$ and $\tau(x, y + 1) = t'$, then $(t, t') \in V$", and "Such a mapping $\tau$ is called a solution for $\mathcal{D}$." (p. 13). Its proof applies the composition table "which applies to all region structures by Theorem 1" (p. 16).

## Depends on

- [The reduction formula of a domino system](domino-reduction-formula.md)
- [General region structures](general-region-structures.md)
- [The quadrant tiling problem](../../../../../TheoryOfComputation/undecidable-problems/wang-tiles/quadrant-tiling/quadrant-tiling-problem.md)

## Proof depends on

- [Every concrete region structure is a general region structure](concrete-region-structures-are-general.md)
- [Diagonal enumeration of the quadrant grid](../../products-of-modal-logics/diagonal-enumeration-of-the-quadrant-grid.md)

## Sources

- C. Lutz and F. Wolter, "Modal logics of topological relations", *Logical Methods in Computer Science* 2(2), Paper 5, pp. 1–41, 2006, doi:10.2168/LMCS-2(2:5)2006; read as [arXiv:cs/0605064v2](https://arxiv.org/abs/cs/0605064v2), the journal's typeset article with its page numbers: Section 5, Definition 7, p. 13, and Lemma 8, p. 16, with its proof, pp. 16–19.

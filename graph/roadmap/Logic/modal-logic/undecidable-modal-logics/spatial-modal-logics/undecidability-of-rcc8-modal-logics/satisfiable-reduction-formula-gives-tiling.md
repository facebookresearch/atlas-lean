# A satisfiable reduction formula gives a tiling of the quadrant

Let $\mathcal{D} = (T, H, V)$ be a domino system and $\varphi_{\mathcal{D}}$ its [reduction formula](domino-reduction-formula.md). If $\varphi_{\mathcal{D}}$ is satisfiable in some region model, on a general or a concrete [region structure](general-region-structures.md), then $\mathcal{D}$ has a solution of the [quadrant tiling problem](../../../../../TheoryOfComputation/undecidable-problems/wang-tiles/quadrant-tiling/quadrant-tiling-problem.md): a map $\tau : \mathbb{N} \times \mathbb{N} \to T$ with $(\tau(x, y), \tau(x + 1, y)) \in H$ and $(\tau(x, y), \tau(x, y + 1)) \in V$ for all $x, y \in \mathbb{N}$.

## Remarks

The page states Lemma 8 of the source (p. 16), which the source notes holds for any region model whatsoever (p. 16), with solutions of domino systems as in its Definition 7 (p. 13). Its proof uses the composition table, valid in every region structure by Theorem 1 (p. 16).

## Depends on

- [The reduction formula of a domino system](domino-reduction-formula.md)
- [General region structures](general-region-structures.md)
- [The quadrant tiling problem](../../../../../TheoryOfComputation/undecidable-problems/wang-tiles/quadrant-tiling/quadrant-tiling-problem.md)

## Proof depends on

- [Concrete region structures are general region structures](concrete-region-structures-are-general.md)
- [Diagonal enumeration of the quadrant grid](../../products-of-modal-logics/diagonal-enumeration-of-the-quadrant-grid.md)

## Sources

- C. Lutz and F. Wolter, "Modal logics of topological relations", *Logical Methods in Computer Science* 2(2), Paper 5, pp. 1–41, 2006, doi:10.2168/LMCS-2(2:5)2006; read as [arXiv:cs/0605064v2](https://arxiv.org/abs/cs/0605064v2), the journal's typeset article with its page numbers: Section 5, Definition 7, p. 13, and Lemma 8, p. 16, with its proof, pp. 16–19.

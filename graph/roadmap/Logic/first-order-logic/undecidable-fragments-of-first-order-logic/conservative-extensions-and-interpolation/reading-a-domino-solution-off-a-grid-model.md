# Reading a solution of a bordered domino system off a grid model

Let $\mathcal D$ be a [bordered domino system](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/translational-tiling-problems/bordered-domino-system.md) with [two-variable sentences](two-variable-sentences-of-a-bordered-domino-system.md) $\varphi_1^{\mathcal D}$ and $\varphi_2^{\mathcal D}$, and use the $R_h/R_v$-paths and open corners of [when the defect sentence holds in an extension of a structure](defect-sentence-in-an-extension.md).

**Lemma.** Let $\mathfrak A$ be a $\Sigma_{\mathcal D}$-structure that satisfies $\varphi_1^{\mathcal D}$. Suppose that no element of $O^{\mathfrak A}$ starts an infinite $R_h/R_v$-path, or a finite $R_h/R_v$-path whose last element is an open corner. Then $\mathcal D$ has a solution.

More precisely, for an element $o$ of $O^{\mathfrak A}\cap E_{\leftarrow}^{\mathfrak A}\cap E_{\downarrow}^{\mathfrak A}$ there are $w,h\ge1$ and elements $a_{i,j}$, $0\le i<w$, $0\le j<h$, with $a_{0,0}=o$, $(a_{i,j},a_{i+1,j})\in R_h^{\mathfrak A}$ and $(a_{i,j},a_{i,j+1})\in R_v^{\mathfrak A}$ whenever both indices are in range, and the tile of $a_{i,j}$ is a solution $\tau(i,j)$ of $\mathcal D$.

## Depends on

- [Bordered domino systems](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/translational-tiling-problems/bordered-domino-system.md)
- [Two-variable sentences of a bordered domino system](two-variable-sentences-of-a-bordered-domino-system.md)
- [When the defect sentence holds in an extension of a structure](defect-sentence-in-an-extension.md), for paths and open corners
- [Interpreting a first-order language](../../../model-theory/first-order-structures-and-their-theories/first-order-structures/interpreting-a-first-order-language.md), for structures

## Proof depends on

None.

## Expansion

The proof builds the grid row by row from the origin, closing each cell because no reachable element is an open corner, and stops at the right and top borders because there is no infinite path. A source check compares the construction with the cited article.

## Sources

- Jean Christoph Jung, Carsten Lutz, Mauricio Martel, Thomas Schneider and Frank Wolter, *Conservative extensions in guarded and two-variable fragments*, ICALP 2017, LIPIcs 80, 108:1–108:14, doi:[10.4230/LIPIcs.ICALP.2017.108](https://doi.org/10.4230/LIPIcs.ICALP.2017.108); arXiv:1705.10115v1, Appendix, Lemma 21 (not read; unverified), as background.

The statement in this form and its proof are derived here.

# The recurring tiling problem is Σ¹₁-complete

Whether a finite set of Wang tiles tiles the positive quadrant with a designated tile occurring infinitely often in the first column is complete for the level $\Sigma^1_1$ of the analytical hierarchy (Harel).

A *tile* is a map $\tau : \{\mathit{east}, \mathit{west}, \mathit{north}, \mathit{south}\} \to C$ into a finite set $C$ of colours. For a finite set $Ti$ of tiles, a *tiling of the positive quadrant* is a map $ti : \mathbb N \times \mathbb N \to Ti$ such that $ti(i, j)(\mathit{east}) = ti(i + 1, j)(\mathit{west})$ and $ti(i, j)(\mathit{north}) = ti(i, j + 1)(\mathit{south})$ for all $i, j$. The *recurring tiling problem* asks, given $Ti$ and a designated $\tau_0 \in Ti$, whether there is a tiling of the positive quadrant with $ti(0, j) = \tau_0$ for infinitely many $j \in \mathbb N$.

**Theorem (Harel).** The recurring tiling problem is [$\Sigma^1_1$](../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-hierarchy/analytical-hierarchy.md)-complete; in particular it is undecidable.

## Depends on

- [Analytical hierarchy](../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-hierarchy/analytical-hierarchy.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Expansion

The source below uses the theorem as known and refers for it to Harel's paper. A good expansion links the problem the proof reduces from and the steps of that reduction.

## Sources

- M. Fortin, L. B. Kuijer, P. Totzke and M. Zimmermann, "HyperLTL Satisfiability Is Highly Undecidable, HyperCTL* is Even Harder", *Logical Methods in Computer Science* 21(1), 2025, article 3, <https://doi.org/10.46298/lmcs-21(1:3)2025>; numbers from arXiv:2303.16699v5, <https://arxiv.org/abs/2303.16699v5>: Section 3.2, the proof of Lemma 3.3 (tiles, tilings of the positive quadrant and the recurring tiling problem), which recalls the result.
- D. Harel, "Recurring dominoes: making the highly undecidable highly understandable", *North-Holland Mathematics Studies* 102:51–71, 1985, <https://doi.org/10.1016/S0304-0208(08)73075-5>: the $\Sigma^1_1$-completeness of the recurring tiling problem, as cited by the first source for this theorem.

# Marking a path makes the defect sentence true

Let $\mathcal D$ be a [bordered domino system](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/translational-tiling-problems/bordered-domino-system.md) with the signature $\Sigma_{\mathcal D}$ and the [defect sentence](two-variable-sentences-of-a-bordered-domino-system.md) $\varphi_2^{\mathcal D}$ over $\Sigma_{\mathcal D}\cup\{P,Q\}$. Let $\mathfrak A$ be a $\Sigma_{\mathcal D}$-structure and let $a_0\in O^{\mathfrak A}$. In both items below $\mathfrak A$ is extended by an interpretation of $P$ and $Q$ on the same domain.

1. Let $a_0,a_1,a_2,\dots$ be an infinite sequence of elements, possibly with repetitions, with $(a_k,a_{k+1})\in R_h^{\mathfrak A}\cup R_v^{\mathfrak A}$ for all $k$. If $Q$ is interpreted as $\{a_0,a_1,a_2,\dots\}$ and $P$ as any set, then $\varphi_2^{\mathcal D}$ holds.
2. Let $a_0,\dots,a_n$ be a finite sequence, $n\ge0$, possibly with repetitions, with $(a_k,a_{k+1})\in R_h^{\mathfrak A}\cup R_v^{\mathfrak A}$ for all $k<n$. Let $b_1,b_2$ be elements with $(a_n,b_1)\in R_h^{\mathfrak A}$ and $(a_n,b_2)\in R_v^{\mathfrak A}$ such that no element $c$ satisfies both $(b_1,c)\in R_v^{\mathfrak A}$ and $(b_2,c)\in R_h^{\mathfrak A}$. If $Q$ is interpreted as $\{a_0,\dots,a_n\}$ and $P$ as $\{c:(b_1,c)\in R_v^{\mathfrak A}\}$, then $\varphi_2^{\mathcal D}$ holds.

## Depends on

- [Bordered domino systems](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/translational-tiling-problems/bordered-domino-system.md)
- [Two-variable sentences of a bordered domino system](two-variable-sentences-of-a-bordered-domino-system.md)
- [Interpreting a first-order language](../../../model-theory/first-order-structures-and-their-theories/first-order-structures/interpreting-a-first-order-language.md), for structures and interpretations

## Proof depends on

None.

## Expansion

Compare the statement with the notions before Lemma 19 of the version cited below.

## Sources

- Jean Christoph Jung, Carsten Lutz, Mauricio Martel, Thomas Schneider and Frank Wolter, *Conservative extensions in guarded and two-variable fragments*, in 44th International Colloquium on Automata, Languages, and Programming (ICALP 2017), LIPIcs 80, 108:1–108:14, 2017, doi:[10.4230/LIPIcs.ICALP.2017.108](https://doi.org/10.4230/LIPIcs.ICALP.2017.108); in arXiv:1705.10115v1, Appendix, Lemma 19 and the definitions before it, p. 16 (not read; unverified): background, for the defect sentence and the notions of the page.
- The statement in this form and its proof are derived here.

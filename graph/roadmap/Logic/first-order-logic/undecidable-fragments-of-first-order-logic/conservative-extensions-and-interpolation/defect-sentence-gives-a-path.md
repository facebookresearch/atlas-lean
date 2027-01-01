# The defect sentence gives an infinite path or a path to an open corner

Let $\mathcal D$ be a [bordered domino system](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/translational-tiling-problems/bordered-domino-system.md) with the [defect sentence](two-variable-sentences-of-a-bordered-domino-system.md) $\varphi_2^{\mathcal D}$ over the signature $\Sigma_{\mathcal D}\cup\{P,Q\}$, and let $\mathfrak B$ be a structure over this signature that satisfies $\varphi_2^{\mathcal D}$. Then there is an element $a_0\in O^{\mathfrak B}\cap Q^{\mathfrak B}$ with one of the following properties.

1. There is an infinite sequence $a_0,a_1,a_2,\dots$ of elements of $Q^{\mathfrak B}$ with $(a_k,a_{k+1})\in R_h^{\mathfrak B}\cup R_v^{\mathfrak B}$ for all $k$.
2. There is a finite sequence $a_0,a_1,\dots,a_n$ of elements of $Q^{\mathfrak B}$, $n\ge0$, with $(a_k,a_{k+1})\in R_h^{\mathfrak B}\cup R_v^{\mathfrak B}$ for all $k<n$, and there are elements $b_1,b_2$ with $(a_n,b_1)\in R_h^{\mathfrak B}$ and $(a_n,b_2)\in R_v^{\mathfrak B}$ such that no element $c$ satisfies both $(b_1,c)\in R_v^{\mathfrak B}$ and $(b_2,c)\in R_h^{\mathfrak B}$.

The interpretations of the predicates of $\Sigma_{\mathcal D}$ other than $O$, $R_h$ and $R_v$ play no role.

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

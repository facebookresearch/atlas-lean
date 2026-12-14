# Multiplication of total partitions is Π₃-definable in Young's lattice with a constant

Let $\mathcal P$ be the set of all integer partitions, including the empty partition, ordered by containment of their Young diagrams as in [Young's lattice](young-s-lattice.md), and $\mathbf Y^\ast = \langle \mathcal P, \le, [1] + [1] \rangle$ Young's lattice with a constant for the partition $(1, 1)$. A partition $[n]$ with a single part is *total*, a partition $m[1]$ all of whose parts are $1$ is *trivial*, and the empty partition is both. A formula is $\Pi_n$ ($\Sigma_n$) if it is equivalent to a prenex formula with $n$ alternating blocks of quantifiers beginning with a universal (existential) block, and $\Delta_0$ if it has no quantifiers.

Wires states that the relation $\{(\rho, \sigma, \pi) : \rho, \sigma, \pi \text{ are total and } \lvert \pi \rvert = \lvert \rho \rvert \, \lvert \sigma \rvert\}$ is $\Pi_3$-definable in $\mathbf Y^\ast$.

## Depends on

- [Young's lattice](young-s-lattice.md)
- [Total and trivial partitions](total-and-trivial-partitions-are-definable-in-young-s-lattice.md)
- [Complete theory of a first-order structure](../../../Logic/first-order-logic/theory-of-structure.md)

## Proof depends on

The prerequisites to separate are described under Expansion.

## Expansion

Wires builds it from the definability of rectangular partitions (Lemma 3.4), Proposition 3.11 and the $\Pi_3$ definitions of $\lvert \pi \rvert \ge \lvert \rho \rvert$ and $\lvert \pi \rvert = \lvert \rho \rvert$ for total $\rho$ (Propositions 3.12 and 3.13); a good expansion has pages for these.

The printed proofs need repair before this page can be expanded: Proposition 3.11 claims the exact frequency of a part, but its branch for parts of non-maximal width only gives the bound $n \le m - t$ (for $\pi = (3, 2, 2)$ the part $2$ occurs twice, yet the displayed condition also accepts $n = 1$); and Proposition 3.13 combines a $\Pi_3$ formula with its negation without showing that the result is again $\Pi_3$. A complete expansion gives corrected formulas and checks both their truth conditions and the $\Pi_3$ bound.

## Sources

- Alexander Wires, "Complexity in Young's lattice", *Annals of Pure and Applied Logic* 173(4), 2022, article 103075, doi:[10.1016/j.apal.2021.103075](https://doi.org/10.1016/j.apal.2021.103075); read as arXiv:1907.13360v1, <https://arxiv.org/abs/1907.13360v1>, whose numbering is used: Section 2 (prenex classes) and Section 3, Lemma 3.4, Propositions 3.11–3.13 and Proposition 3.14 (whose displayed set names $k$ for $\sigma$).

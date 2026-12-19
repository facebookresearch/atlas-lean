# Addition of total partitions is Π₃-definable in Young's lattice with a constant

Let $\mathcal P$ be the set of all integer partitions, including the empty partition, ordered by containment of their Young diagrams as in [Young's lattice](young-s-lattice.md), and $\mathbf Y^\ast = \langle \mathcal P, \le, [1] + [1] \rangle$ Young's lattice with a constant for the partition $(1, 1)$. A partition $[n]$ with a single part is *total*, a partition $m[1]$ all of whose parts are $1$ is *trivial*, and the empty partition is both. A formula is $\Pi_n$ ($\Sigma_n$) if it is equivalent to a prenex formula with $n$ alternating blocks of quantifiers beginning with a universal (existential) block, and $\Delta_0$ if it has no quantifiers.

Wires states that the relation $\{(\rho, \sigma, \pi) : \rho, \sigma, \pi \text{ are total and } \lvert \rho \rvert + \lvert \sigma \rvert = \lvert \pi \rvert\}$, where $\lvert \pi \rvert$ is the size of $\pi$, is $\Pi_3$-definable in $\mathbf Y^\ast$.

## Depends on

- [Young's lattice](young-s-lattice.md)
- [Total and trivial partitions](total-and-trivial-partitions-are-definable-in-young-s-lattice.md)
- [Complete theory of a first-order structure](../../../Logic/first-order-logic/theory-of-structure.md)

## Proof depends on

The prerequisites to separate are described under Expansion.

## Expansion

Wires defines it from the $\Pi_2$ definitions of the partitions with distinct parts (Proposition 3.5), of the pairs $([n], \pi)$ with $[n]$ a part of $\pi$ (Proposition 3.6) and of the factorial partitions (Proposition 3.8), with Lemma 3.9; a good expansion has pages for these.

The printed proofs need repair before this page can be expanded: in the criterion of Proposition 3.6 the inequality is reversed (as stated it accepts $n = 2$ as a part of $[3]$, while the proof's last line uses the opposite sign), and the conditions displayed in Proposition 3.10 do not define addition: its two strict inequalities exclude a zero summand, although the statement includes the empty partition, and the staircase test only checks that an interval of parts has length at least $\lvert \sigma \rvert$, which accepts $([1], [1], [3])$. A complete expansion gives corrected formulas and checks both their truth conditions and the $\Pi_3$ bound.

## Sources

- Alexander Wires, "Complexity in Young's lattice", *Annals of Pure and Applied Logic* 173(4), 2022, article 103075, doi:[10.1016/j.apal.2021.103075](https://doi.org/10.1016/j.apal.2021.103075); read as arXiv:1907.13360v1, <https://arxiv.org/abs/1907.13360v1>, whose numbering is used: Section 2 (prenex classes) and Section 3, Propositions 3.5, 3.6 and 3.8, Lemma 3.9 and Proposition 3.10 with its proof.

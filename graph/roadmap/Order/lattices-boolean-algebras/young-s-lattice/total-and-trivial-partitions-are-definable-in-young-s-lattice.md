# Total and trivial partitions are definable in Young's lattice with a constant

Let $\mathcal P$ be the set of all integer partitions, including the empty partition, ordered by containment of their Young diagrams as in [Young's lattice](young-s-lattice.md), and $\mathbf Y^\ast = \langle \mathcal P, \le, [1] + [1] \rangle$ Young's lattice with a constant for the partition $(1, 1)$. A partition $[n]$ with a single part is *total*, a partition $m[1]$ all of whose parts are $1$ is *trivial*, and the empty partition is both. A formula is $\Pi_n$ ($\Sigma_n$) if it is equivalent to a prenex formula with $n$ alternating blocks of quantifiers beginning with a universal (existential) block, and $\Delta_0$ if it has no quantifiers.

In $\mathbf Y^\ast$ the set of total partitions is $\Delta_0$-definable, by $\pi \not\ge [1] + [1]$, and the set of trivial partitions is $\Pi_1$-definable by $\forall x\,(x\le\pi\to(x\le c\lor c\le x))$, where $c=[1]+[1]$.

## Depends on

- [Young's lattice](young-s-lattice.md)
- [Complete theory of a first-order structure](../../../Logic/first-order-logic/theory-of-structure.md)

## Proof depends on

None.

## Proof sketch

A partition is a single row or empty exactly when it does not contain the two-box column $c$. All diagrams below a single column are columns and hence comparable to $c$. Any diagram with a row of length at least two contains the two-box row $[2]$, which is incomparable with $c$. This gives the displayed universal formula, including the empty partition.

## Sources

- Alexander Wires, "Complexity in Young's lattice", *Annals of Pure and Applied Logic* 173(4), 2022, article 103075, doi:[10.1016/j.apal.2021.103075](https://doi.org/10.1016/j.apal.2021.103075); read as arXiv:1907.13360v1, <https://arxiv.org/abs/1907.13360v1>, whose numbering is used: Section 2 (prenex classes) and Section 3, the paragraph before Lemma 3.1 and Lemma 3.1 with its proof.

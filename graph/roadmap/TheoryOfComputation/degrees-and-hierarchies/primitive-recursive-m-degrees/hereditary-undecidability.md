# Hereditary undecidability of the primitive recursive many-one degrees

Let $\mathbf C_m^{\mathrm{pr}}$ be the upper semilattice of primitive recursive many-one degrees of computable sets of natural numbers, omitting the degrees of $\varnothing$ and $\mathbb N$. Its first-order theory in the language of the degree order $\leq$ and join $\vee$ is **hereditarily undecidable**.

More precisely, let $V$ be the set of valid sentences in this language. For every set $X$ of sentences with $V\subseteq X\subseteq\operatorname{Th}(\mathbf C_m^{\mathrm{pr}})$, membership in $X$ is undecidable. In particular this includes every subtheory in the same language; $X$ itself need not be closed under deduction.

## Proof sketch

Following the method of Downey and Nies for low-complexity time classes, Kalmurzayev, Bazhenov and Iskakov choose a super pr-sparse set $A$. Its degree $a$ is not $0$, since $A$ is not primitive recursive. The proof uses an effectively dense $\Sigma^0_2$-Boolean presentation of the complemented degrees below $a$, with bottom $0$ and top $a$. Degrees below $a$ code its $\Sigma^0_2$-ideals. The interpretation uses only the parameter $a$; Nies’s ideal-lattice theorem and transfer give the conclusion in the language without that parameter.

## Depends on

- [The upper semilattice of computable primitive recursive many-one degrees](degree-semilattice.md)
- [Hereditarily Undecidable](../../../Logic/model-theory/undecidable-theories/hereditarily-undecidable.md)
- [Complete theory of a first-order structure](../../../Logic/first-order-logic/theory-of-structure.md)

## Proof depends on

- [Existence of a super pr-sparse set](sparse-set-exists.md)
- [Presenting the complemented degrees by sparse slices](presenting-complemented-degrees.md)
- [Interpreting the ideal lattice by inclusion of traces](trace-interpretation.md)
- [Nies’s hereditary undecidability theorem for ideal lattices](nies-ideal-lattice-theorem.md)
- [Transfer of hereditary undecidability through an interpretation with parameters](interpretation-transfer.md)

## Sources

- B. S. Kalmurzayev, N. A. Bazhenov and A. M. Iskakov, [“Undecidability of the degree structure of primitive recursive $m$-reducibility”](https://doi.org/10.1093/logcom/exae074), *Journal of Logic and Computation* **35**(4), exae074 (2025); numbering in [arXiv:2311.15253v1](https://arxiv.org/abs/2311.15253v1), “A note on the degree structure of primitive recursive $m$-reducibility”, Theorem 1, §2 (proof scheme) and §4 (parameter and interpretation formulas).
- A. Nies, [“Intervals of the lattice of computably enumerable sets and effective Boolean algebras”](https://doi.org/10.1112/S0024609397003548), *Bulletin of the London Mathematical Society* **29**(6), 683–692 (1997), [author’s copy](https://www.cs.auckland.ac.nz/~nies/papers_till_09/NiesIntervalsCEsets.pdf), pp. 684–686, hereditary undecidability, transfer and the ideal-lattice theorem.

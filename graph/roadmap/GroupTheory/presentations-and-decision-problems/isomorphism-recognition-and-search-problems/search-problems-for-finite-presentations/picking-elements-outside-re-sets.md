# No algorithm picks a number outside a recursively enumerable set from distinct numbers at most one of which lies in it

Fix the numbering of the partial recursive functions that the source uses (p. 5): in a fixed effective enumeration $T_0, T_1, \ldots$ of the Turing machines with tape alphabet $\{s_0, s_1\}$, the partial function $\varphi_m$ sends $n$ to the output of $T_m$ on the tape $s_1^{n+1}$, and $W_m$ is the set of the $n$ for which $T_m$ halts on that tape. Fix $k \ge 1$.

**Lemma (Chiodo).** No partial recursive function $g$ of $k + 2$ arguments has the property that, for all $n \in \mathbb N$ and all pairwise distinct $x_0, \ldots, x_k \in \mathbb N$ of which at most one lies in $W_n$, the value $g(n, x_0, \ldots, x_k)$ is defined and is one of $x_0, \ldots, x_k$ that does not lie in $W_n$.

## Depends on

- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Parametrized s-m-n theorem](../../../../TheoryOfComputation/computability/exists-computable-code.md) (the s-m-n theorem, stated there for codes of partial recursive functions)
- [Rogers's fixed-point theorem for acceptable numberings](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/rice-s-theorem-for-acceptable-numberings/acceptable-numbering-fixed-point.md) (Kleene's recursion theorem, for the numbering $\varphi_m$ and the function $s$ given by the s-m-n property)

## Expansion

A good expansion adds a page stating that the numbering $\varphi_m$ meets the hypotheses of [Rogers's fixed-point theorem](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/rice-s-theorem-for-acceptable-numberings/acceptable-numbering-fixed-point.md): its universal function is partial computable, every partial computable function has an index in it, and it has the s-m-n property, which the source cites from Rogers's book as its Theorem 3.1 (p. 6).

## Sources

- M. Chiodo, *Finding non-trivial elements and splittings in groups*, Journal of Algebra 331 (2011), no. 1, 271–284, doi:[10.1016/j.jalgebra.2010.12.013](https://doi.org/10.1016/j.jalgebra.2010.12.013) (not read; unverified); read in arXiv:1002.2786v3, <https://arxiv.org/abs/1002.2786v3>, by the same author with the same title, whose numbering and pagination are used: Definition 2.1 and the numbering after it (p. 5), Theorems 3.1 and 3.2 (p. 6), and Lemma 3.4 with its proof (p. 7), stated here for pairwise distinct inputs, the case its proof and its use in Lemma 6.5 (pp. 11–12) need.
- H. Rogers Jr., *Theory of recursive functions and effective computability*, MIT Press, 1987 (not read; unverified): §1.8, Theorem V, and §11.2, Theorem I.

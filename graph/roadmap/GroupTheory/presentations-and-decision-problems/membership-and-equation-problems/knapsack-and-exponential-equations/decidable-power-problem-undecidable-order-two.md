# A finitely presented group with decidable power problem but undecidable power problem of order two

There is a finitely presented group with decidable conjugacy problem in which one can decide whether an element is a power of another, but cannot decide whether an element is a product $g_1^{z_1} g_2^{z_2}$ of powers of two given elements.

For a group $G$ given by a recursive presentation and $n \ge 1$, let $\mathrm{P}[n]$ be the set of tuples $(g_0, g_1, \dots, g_n) \in G^{n+1}$ for which the equation $g_0 = g_1^{z_1} \cdots g_n^{z_n}$ has a solution $(z_1, \dots, z_n) \in \mathbb{Z}^n$; the power problem of order $n$ is the membership problem for $\mathrm{P}[n]$, with elements given as words in the generators. The case $n = 1$ is the power problem.

There exists a finitely presented group $G$ such that $\mathrm{P}[1]$ is decidable and $\mathrm{P}[2]$ is undecidable; moreover $G$ has decidable conjugacy problem (Theorem A of the source).

The source allows recursive presentations on countably many generators, as for the auxiliary group of Proposition 2.1; the group $G$ of the theorem is finitely presented, so it is recursively presented in the finitely generated sense of the linked page. Decidability of $\mathrm{P}[n+1]$ implies decidability of $\mathrm{P}[n]$, by padding with the identity, so the theorem shows that this hierarchy is strict at its first step.

## Depends on


- [Power problem of a finitely generated group](../../conjugacy-order-and-power-problems/order-and-power-problems/power-problem.md)
- [Group](../../../group-basics/group.md)
- [Recursively presented group](../../../orderable-groups/word-problem-for-orderable-groups/is-recursively-presented.md)
- [Solvable conjugacy problem for a quotient of a free group](../../decision-problems-in-free-abelianized-extensions/conjugacy-problem-solvable.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Finitely presented group](../../finite-generation-and-presentation/finitely-presented-group.md)

## Proof depends on


- [A power-exponent bound after substituting in a free group](free-group-substitution-power-bound.md)
- [Two-power equations detect the range of the indexing map](two-power-equations-detect-range.md)
- [Two-power equations reduce along a computable embedding](two-power-reduction-along-embeddings.md)

## Expansion

For the auxiliary group in Proposition 2.1, Claim 2 establishes undecidability at order two by encoding membership in the range of the indexing function. Decidability of the ordinary power problem still requires the word-problem algorithm of Claim 1 and the power-problem algorithm of Claim 3. These use free-product normal forms and the substitution estimate of Lemma 2.3; the power-problem argument also uses the ordinary free-group exponent bound of Lemma 2.2.

The finite-presentation step still requires the computable embedding into a finitely presented group with decidable conjugacy and power problems. Theorem 3.1 and Remark 3.2 describe the construction through a sequence of HNN extensions, a two-generator encoding, an embedding into a finitely presented group, and a final application of the two-generator encoding. Once the computable embedding is available, the solution-set reduction from the proof of Theorem A transfers undecidability at order two.

## Sources

- O. Bogopolski and A. Ivanov, "Decidability problem for exponential equations in finitely presented groups", Canadian Mathematical Bulletin 66 (2023), no. 3, 731–748, https://doi.org/10.4153/s0008439522000698; read in arXiv:2105.06842v1 (titled "Notes about decidability of exponential equations") (Theorem A in the introduction, Proposition 2.1 and the proof of Theorem A in Section 3 of arXiv:2105.06842v1).

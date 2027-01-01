# The Diophantine problem over the positive integers with addition and x·2^y is undecidable

There is no algorithm that decides whether a system of equations over the structure $\langle \mathbb{N}_{>0}; +, x \cdot 2^y, \le, 1 \rangle$ has a solution, although the corresponding problem with $x \mapsto 2^x$ in place of $x \cdot 2^y$ is decidable.

Let $\widetilde{N} = \langle \mathbb{N}_{>0}; +, x \cdot 2^y, \le, 1 \rangle$: the positive integers with addition, the binary operation $(x, y) \mapsto x \cdot 2^y$, the order $\le$ and the constant $1$. An equation over $\widetilde{N}$ is an atomic formula $s = t$ (or $s \le t$) between terms built from variables, $1$, $+$ and $x \cdot 2^y$. The *Diophantine problem* $\mathcal{DP}(\widetilde{N})$ asks, for a given finite system of such equations, whether it has a solution in positive integers.

**Theorem (Rybalov).** $\mathcal{DP}(\widetilde{N})$ is undecidable.

Conventions: the solutions range over $\mathbb{N}_{>0}$; multiplication of two variables is not a basic operation of $\widetilde{N}$. By Semenov's theorem the first-order theory of $\langle \mathbb{N}; +, x \mapsto 2^x, 1 \rangle$ is decidable, so its Diophantine problem is decidable; and the Diophantine problem over $\langle \mathbb{N}; +, \mid \rangle$ is decidable by Beltjukov and Lipshitz. As a consequence of the theorem, $\widetilde{N}$, a structure related to power circuits, is not an automatic structure, since automatic structures have decidable first-order theories.

## Depends on

- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Davis–Putnam–Robinson–Matiyasevich theorem](../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/dprm-theorem.md)
- [Hilbert's tenth problem over the natural numbers is undecidable with nine unknowns](h10-over-n-with-nine-unknowns.md)
- [The simpler Hilbert's tenth problem (SHTP) is undecidable](../../../Logic/first-order-logic/undecidable-fragments-of-first-order-logic/two-variable-logic-and-its-extensions/percentage-quantifiers/simpler-hilbert-s-tenth-problem-is-undecidable.md)
- [Decidability transfers along mapping reductions](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Expansion

Both the nine-variable problem and SHTP allow zero. A full expansion should cover:

- Undecidability of Hilbert's tenth problem with solutions restricted to $\mathbb{N}_{>1}$.
- Diophantine definitions of divisibility, strict order, the binary logarithm and squaring over $\widetilde{N}$, with their precise domains.
- A Diophantine definition over $\widetilde{N}$ of multiplication of integers greater than $1$.
- A computable reduction from polynomial solvability over $\mathbb{N}_{>1}$ to $\mathcal{DP}(\widetilde{N})$.

## Sources

- Alexander Rybalov, *On the Diophantine problem related to power circuits*, J. Groups Complex. Cryptol. 18 (2026), no. 1, https://doi.org/10.46298/jgcc.2026.18.1.17270; Theorem 2.9 in Section 2 of arXiv:2601.00835v4, with Lemma 2.1 and Corollary 2.2 (solutions in $\mathbb{N}_{>k}$) and Lemmas 2.3–2.8 (divisibility, order, logarithm, squaring and multiplication) in that section.

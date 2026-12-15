# The Diophantine problem over the positive integers with addition and x·2^y is undecidable

There is no algorithm that decides whether a system of equations over the structure $\langle \mathbb{N}_{>0}; +, x \cdot 2^y, \le, 1 \rangle$ has a solution, although the corresponding problem with $x \mapsto 2^x$ in place of $x \cdot 2^y$ is decidable.

Let $\widetilde{N} = \langle \mathbb{N}_{>0}; +, x \cdot 2^y, \le, 1 \rangle$: the positive integers with addition, the binary operation $(x, y) \mapsto x \cdot 2^y$, the order $\le$ and the constant $1$. An equation over $\widetilde{N}$ is an atomic formula $s = t$ (or $s \le t$) between terms built from variables, $1$, $+$ and $x \cdot 2^y$. The *Diophantine problem* $\mathcal{DP}(\widetilde{N})$ asks, for a given finite system of such equations, whether it has a solution in positive integers.

**Theorem (Rybalov).** $\mathcal{DP}(\widetilde{N})$ is undecidable.

Conventions: the solutions range over $\mathbb{N}_{>0}$; multiplication of two variables is not a basic operation of $\widetilde{N}$. By Semenov's theorem the first-order theory of $\langle \mathbb{N}; +, x \mapsto 2^x, 1 \rangle$ is decidable, so its Diophantine problem is decidable; and the Diophantine problem over $\langle \mathbb{N}; +, \mid \rangle$ is decidable by Beltjukov and Lipshitz. As a consequence of the theorem, $\widetilde{N}$, a structure related to power circuits, is not an automatic structure, since automatic structures have decidable first-order theories.

## Depends on

- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Davis–Putnam–Robinson–Matiyasevich theorem](../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/dprm-theorem.md)
- [Diophantine solvability over the natural numbers reduces to solvability above any fixed bound](diophantine-reduction-to-solutions-above-k.md)
- [The Diophantine problem with all unknowns above any fixed natural-number bound is undecidable](diophantine-problem-above-k-is-undecidable.md)
- [Divisibility of natural numbers is equivalent to divisibility of their powers of two minus one](divisibility-of-exponents-and-mersenne-numbers.md)
- [Divisibility is Diophantine definable over the positive integers with addition and x·2^y](divisibility-is-diophantine-over-addition-and-x-2-y.md)
- [Strict order is Diophantine definable over the positive integers with addition and x·2^y](strict-order-is-diophantine-over-addition-and-x-2-y.md)
- [The integer binary logarithm is Diophantine definable over the positive integers with addition and x·2^y](binary-logarithm-is-diophantine-over-addition-and-x-2-y.md)
- [Squaring is Diophantine definable over the positive integers with addition and x·2^y](squaring-is-diophantine-over-addition-and-x-2-y.md)
- [Multiplication is Diophantine definable over the positive integers with addition and x·2^y](multiplication-is-diophantine-over-addition-and-x-2-y.md)

## Expansion

- Prove that every finite system of polynomial equations over $\mathbb{N}_{>1}$ is equivalent to a system of equations of the forms $x_i=x_jx_k$, $x_i=x_j+x_k$, $x_i=x_j+1$ and $x_i=x_j$ in additional unknowns over $\mathbb{N}_{>1}$ (stated without proof in Rybalov, Section 2, proof of Theorem 2.9).
- Prove that for every positive integer $x$, $x>1$ if and only if there is a positive integer $z$ with $1+z=x$ (Rybalov, Section 2, proof of Theorem 2.9).

## Sources

- Alexander Rybalov, *On the Diophantine problem related to power circuits*, J. Groups Complex. Cryptol. 18 (2026), no. 1, https://doi.org/10.46298/jgcc.2026.18.1.17270; Theorem 2.9 in Section 2 of arXiv:2601.00835v4, with Lemma 2.1 and Corollary 2.2 (solutions in $\mathbb{N}_{>k}$) and Lemmas 2.3–2.8 (divisibility, order, logarithm, squaring and multiplication) in that section.

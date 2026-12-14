# Every recursively enumerable set has a three-quantifier representation with a bounded universal quantifier

Let all variables range over the nonnegative integers. A set $R$ of nonnegative integers is *represented* by a formula $\mathfrak F$ with one free variable $a$ if $a \in R \Leftrightarrow \mathfrak F$ holds for every $a$. Every recursively enumerable set of nonnegative integers is represented by a formula

$$\exists b \, \exists c \, \forall f \, [f \le F(a, b, c) \Rightarrow W(a, b, c, f) > 0]$$

for some polynomials $F$ and $W$ with integer coefficients.

## Depends on

- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Davis–Putnam–Robinson–Matiyasevich theorem](../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/dprm-theorem.md), for the Diophantine representation $\exists h_1 \dots \exists h_\delta\, [R(a, h_1, \dots, h_\delta) = 0]$ the proof starts from

## Expansion

The source packs the $\delta$ witnesses into the pair $\langle b, c \rangle$ and builds the representation in its Sections 3–6, first in the form (1) of its Theorem 1 and then, by the transformations in the proof of Theorem 2, in the form above; a good expansion has pages for these steps.

## Sources

- Yu. V. Matiyasevich and Julia Robinson, *Two universal 3-quantifier representations of recursively enumerable sets* (in Russian), in: Teoriya Algorifmov i Matematicheskaya Logika (volume dedicated to A. A. Markov), Vychislitel'nyi Tsentr Akademii Nauk SSSR, Moscow, 1974, pp. 112–123 (no DOI); read in the English translation arXiv:0802.1052v1, <https://arxiv.org/abs/0802.1052v1>: Section 1 (conventions), Section 2 (representations (1) and (2)), Section 3 (the starting formula (3)), and Theorem 2 with its proof.

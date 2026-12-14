# Diophantine sentences over the positive integers with prefix ∃∃∀∃ are undecidable

There is no algorithm that decides, for an arbitrary polynomial $f(u, v, x, y)$ with integer coefficients, whether the sentence $\exists u \, \exists v \, \forall x \, \exists y \; f(u, v, x, y) = 0$ holds with all variables ranging over the positive integers.

Let $\mathbb{N}_{>0} = \{1, 2, 3, \dots\}$ be the set of positive integers. For a polynomial $f \in \mathbb{Z}[u, v, x, y]$ consider the sentence

$$
\exists u \in \mathbb{N}_{>0} \; \exists v \in \mathbb{N}_{>0} \; \forall x \in \mathbb{N}_{>0} \; \exists y \in \mathbb{N}_{>0} \quad f(u, v, x, y) = 0 .
$$

**Theorem (Matiyasevich–Robinson).** There is no algorithm that decides, for an arbitrary $f \in \mathbb{Z}[u, v, x, y]$, whether this sentence is true.

Conventions: the quantifier prefix $\exists\exists\forall\exists$, with exactly four variables in this order, is fixed and the polynomial is the input; all variables range over the positive integers $\mathbb{N}_{>0}$, the domain of quantification in the source (Remark 4 of its introduction).


## Depends on

- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Every recursively enumerable set has a three-quantifier representation with a bounded universal quantifier](bounded-universal-three-quantifier-representation-of-recursively-enumerable-sets.md)
- [The halting problem is recognizable by multi-stack machines](../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/tm2-recognizable-halting.md)
- [The halting problem is undecidable by multi-stack machines](../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/not-tm2-decidable-halting.md)

## Sources

- J. Maurice Rojas, *On the complexity of Diophantine geometry in low dimensions*, in: Proceedings of the 31st Annual ACM Symposium on Theory of Computing (STOC 1999), ACM, 1999, pp. 527–536, https://doi.org/10.1145/301250.301395, read in the copy arXiv:math/9811088v1, where the statement is recalled as established, with references to Matiyasevich and Robinson and to Jones, in the subsection "Dimensions One and Two" of the introduction, with quantifiers ranging over the positive integers by Remark 4 of the introduction.
- Yu. V. Matiyasevich and Julia Robinson, *Two universal 3-quantifier representations of recursively enumerable sets* (in Russian), in: Teoriya Algorifmov i Matematicheskaya Logika (volume dedicated to A. A. Markov), Vychislitel'nyi Tsentr Akademii Nauk SSSR, Moscow, 1974, pp. 112–123 (no DOI); read in the English translation arXiv:0802.1052v1, <https://arxiv.org/abs/0802.1052v1>: the representations (1) and (2) of its introduction and Theorem 2 (every recursively enumerable set of nonnegative integers is represented by a formula of the form (2)), on its own page.
- J. P. Jones, *Classification of quantifier prefixes over Diophantine equations*, Z. Math. Logik Grundlag. Math. 27 (1981), no. 25–30, 403–410, https://doi.org/10.1002/malq.19810272504, cited beside the source above.

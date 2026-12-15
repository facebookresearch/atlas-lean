# Validity in Nakamura's system L is undecidable

**Theorem (Nakamura).** The set of valid formulas of [Nakamura's system L](system-l.md) is undecidable: no algorithm decides, for a formula of $L$, whether it is valid.

The page assumes that formulas of $L$ are coded by natural numbers through a Gödel numbering under which the code of each propositional variable is computable from its letter and index, the operations $X$, $Y$, $Z$, $\exists_x$, $\exists_y$, $\exists_z$, $\Diamond$, $\neg$ and $\vee$ are computable on codes, the letter and index of a variable and the main operation and immediate subformulas of a formula are computable from its code, and the set of codes is decidable. A set of formulas is decidable when the set of codes of its members is [decidable by a multi-stack machine](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md), and undecidable otherwise.

## Remarks

The source states: "(3) Thus it will be shown that the decision problem of the infinitely many-valued propositional calculus is recursively unsolvable." (p. 145), and: "Now, assume that the decision problem of validity in $L$ is recursively solvable. Then, we have an effective procedure to decide whether or not an arbitrary wff $\widetilde{\mathfrak{A}}^*$ in $L$ is valid. Thus, from Theorem 1 and 2 we have also an effective procedure to decide whether or not $\mathfrak{A}^*$ in $K$ is universally valid. But, $\mathfrak{A}^*$ is Surányi's reduction form of $\mathfrak{A}$. Therefore it follows that the decision problem of predicate calculus is recursively solvable. This is contradict with (2) in §0. Thus, we know that the decision problem in $L$ is recursively unsolvable." (p. 148). Item (2) of §0 reads: "It is well known that the decision problem of the first-order predicate calculus is recursively unsolvable." (p. 145).

The page adds the coding of formulas; the source does not fix one.

## Depends on

- [Nakamura's infinitely many-valued system L](system-l.md)
- Valid formulas of Nakamura's system L
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Nakamura's translation of Surányi reduction forms into L](translation-of-suranyi-forms.md)
- [A Surányi reduction form whose translation is valid in L is universally valid](validity-in-l-implies-universal-validity.md)
- The translation into L of a universally valid Surányi reduction form is valid
- [Validity of first-order sentences is undecidable](../../../../TheoryOfComputation/undecidable-problems/church-s-theorem/validity-of-first-order-sentences-is-undecidable.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- A. Nakamura, "On a propositional calculus whose decision problem is recursively unsolvable", *Nagoya Mathematical Journal* 38, 1970, pp. 145–152, [doi:10.1017/S0027763000013593](https://doi.org/10.1017/S0027763000013593); read in the published version, as page images of the open-access copy on Cambridge Core: §0, p. 145, and §2, p. 148 (the derivation from Theorems 1 and 2).

# The two-variable fragment of intuitionistic predicate logic is undecidable

The [two-variable fragment](two-variable-fragment-qint-2.md) $\mathbf{QInt}(2)$ of [$\mathbf{QInt}$](../quantified-intuitionistic-logic-qint.md), without constants, function symbols or equality, is undecidable: the predicate "$n$ codes a formula in $\mathbf{QInt}(2)$" on $\mathbb{N}$ is not [decidable by a multi-stack machine](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md).

The page assumes that the formulas of the language of $\mathbf{QInt}$ are coded by natural numbers through a coding computable in both directions: the code of a formula is computable from the formula, and from a number one can compute whether it codes a formula and, if it does, the formula.

## Remarks

The source states: "Here we show that the two-variable fragment of first-order intuitionistic logic is *undecidable*, even without constants and equality." (Section 1, p. 2), and "Theorem 1. $\mathbf{QInt(2)}$ is undecidable." (p. 3). Its proof begins: "The following $\mathbb{N} \times \mathbb{N}$ *tiling problem* is known to be undecidable [1]" (p. 3), where "[1] R. Berger, *The undecidability of the domino problem*, Memoirs of the AMS, vol. 66 (1966)." (p. 10), and "We reduce this tiling problem to the complement of $\mathbf{QInt(2)}$, that is, to the set of two-variable formulas that are refutable in some first-order intuitionistic Kripke models." (p. 3). The source fixes no coding of formulas; the page adds the coding and reads "undecidable" as the predicate on codes not being decidable by a multi-stack machine.

The source's claims beyond the statement above. "the two-variable fragment of classical first-order logic is decidable [23], while with three variables it becomes undecidable [26], even without constants and equality." (Section 1, p. 1), and "according to results of Bull [3], Mints [22] and Ono [24], the one-variable fragment (which is equivalent to propositional intuitionistic modal logic $\mathbf{MIPC}$ in the same way as the one-variable fragment of classical logic is equivalent to propositional modal logic $\mathbf{S5}$) is decidable." (p. 1), where [23] is M. Mortimer, "On languages with two variables" (1975), [26] a paper of J. Surányi (1943), and [3], [22] and [24] papers of R. A. Bull (1966), G. Mints (1968) and H. Ono (1977) (pp. 10–11). The cited papers were not read.

## Depends on

- [The two-variable fragment $\mathbf{QInt}(2)$](two-variable-fragment-qint-2.md)
- [Quantified intuitionistic logic $\mathbf{QInt}$](../quantified-intuitionistic-logic-qint.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The formula $\varphi_T$ is computable from a listing of $T$](tiling-formula-is-computable.md)
- [If $\varphi_T$ is not in $\mathbf{QInt}(2)$, then $T$ tiles $\mathbb{N} \times \mathbb{N}$](refuted-tiling-formula-gives-a-tiling.md)
- [A tiling of $\mathbb{N} \times \mathbb{N}$ gives an infinite fan refuting $\varphi_T$ at its root](tilings-give-infinite-fans-refuting-phi-t.md)
- [The tiling problem is undecidable](../../../../../TheoryOfComputation/undecidable-problems/wang-tiles/the-tiling-problem-is-undecidable.md)
- [Compactness criterion for Wang tilings](../../../../../TheoryOfComputation/undecidable-problems/wang-tiles/exists-valid-iff-squares.md)
- [Restriction of a plane tiling](../../../../../TheoryOfComputation/undecidable-problems/wang-tiles/restrict.md)
- [Decidability transfers along mapping reductions](../../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)
- [Decidability by multi-stack machines is closed under complement](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/not.md)

## Sources

- R. Kontchakov, A. Kurucz and M. Zakharyaschev, "Undecidability of first-order intuitionistic and modal logics with two variables", *Bulletin of Symbolic Logic* 11(3):428–438, 2005, doi:[10.2178/bsl/1122038996](https://doi.org/10.2178/bsl/1122038996); read in the authors' copy at <https://www.dcs.bbk.ac.uk/~roman/papers/expfo.pdf>, whose abstract is the journal's, and cited by its page numbers (1–11), since the journal version could not be opened: Section 1, pp. 1–2; Section 2, Theorem 1 and its proof, pp. 3–5; the references, pp. 10–11.

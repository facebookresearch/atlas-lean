# The two-variable fragment of intuitionistic predicate logic is undecidable

The [two-variable fragment](two-variable-fragment-qint-2.md) $\mathbf{QInt}(2)$ of [$\mathbf{QInt}$](../quantified-intuitionistic-logic-qint.md), without constants, function symbols or equality, is undecidable: the predicate on $\mathbb{N}$ that holds of $n$ exactly when $n$ codes a formula in $\mathbf{QInt}(2)$ is not [decidable by a multi-stack machine](../../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md).

The page assumes that the formulas of the language of $\mathbf{QInt}$ are coded by natural numbers through a coding computable in both directions: the code of a formula is computable from the formula, and from a number one can compute whether it codes a formula and, if it does, the formula.

## Remarks

The source's proof of Theorem 1 (p. 3) takes from its reference [1] that the tiling problem for $\mathbb{N} \times \mathbb{N}$ is undecidable, R. Berger, *The undecidability of the domino problem*, Memoirs of the AMS 66 (1966) (p. 10), and reduces that problem to the two-variable formulas outside $\mathbf{QInt(2)}$, namely those refuted by some first-order intuitionistic Kripke model (p. 3). The source fixes no coding of formulas; the page adds the coding and reads undecidability as the predicate on codes not being decidable by a multi-stack machine.

The source's claims beyond the statement above. Decidability holds for classical first-order logic with two variables [23] and fails with three [26], even when constants and equality are absent (Section 1, p. 1); the one-variable fragment of $\mathbf{QInt}$ is decidable (Bull [3], Mints [22], Ono [24]), and it corresponds to $\mathbf{MIPC}$, a propositional intuitionistic modal logic, much as classical logic with one variable corresponds to the propositional modal logic $\mathbf{S5}$ (p. 1). Here [23] is M. Mortimer, *On languages with two variables* (1975), [26] a paper of J. Surányi (1943), and [3], [22] and [24] papers of R. A. Bull (1966), G. Mints (1968) and H. Ono (1977) (pp. 10–11). The cited papers were not read.

## Depends on

- [The two-variable fragment $\mathbf{QInt}(2)$](two-variable-fragment-qint-2.md)
- [Quantified intuitionistic logic $\mathbf{QInt}$](../quantified-intuitionistic-logic-qint.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The formula $\varphi_T$ is computable from a listing of $T$](tiling-formula-is-computable.md)
- [If $\varphi_T$ is not in $\mathbf{QInt}(2)$, then $T$ tiles $\mathbb{N} \times \mathbb{N}$](refuted-tiling-formula-gives-a-tiling.md)
- [A tiling of $\mathbb{N} \times \mathbb{N}$ gives an infinite fan refuting $\varphi_T$ at its root](tilings-give-infinite-fans-refuting-phi-t.md)
- [The tiling problem is undecidable](../../../../../TheoryOfComputation/undecidable-problems/wang-tiles/the-tiling-problem-is-undecidable.md)
- [Compactness criterion for Wang tilings](../../../../../TheoryOfComputation/undecidable-problems/wang-tiles/exists-valid-iff-squares.md)
- [Restriction of a plane tiling](../../../../../TheoryOfComputation/undecidable-problems/wang-tiles/restrict.md)
- [Decidability transfers along mapping reductions](../../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)
- [Decidability by multi-stack machines is closed under complement](../../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/not.md)

## Sources

- R. Kontchakov, A. Kurucz and M. Zakharyaschev, "Undecidability of first-order intuitionistic and modal logics with two variables", *Bulletin of Symbolic Logic* 11(3):428–438, 2005, doi:[10.2178/bsl/1122038996](https://doi.org/10.2178/bsl/1122038996); read in the authors' copy at <https://www.dcs.bbk.ac.uk/~roman/papers/expfo.pdf>, whose abstract is the journal's, and cited by its page numbers (1–11), since the journal version could not be opened: Section 1, pp. 1–2; Section 2, Theorem 1 and its proof, pp. 3–5; the references, pp. 10–11.

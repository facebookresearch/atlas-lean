# Sets of two-variable formulas that contain $\mathbf{QInt}(2)$ and are true in all infinite fans are undecidable

Let $\Sigma$ be any set of [two-variable formulas](two-variable-fragment-qint-2.md) that contains $\mathbf{QInt}(2)$ and whose formulas are all true in every [infinite fan](infinite-fan.md), where a formula $\varphi$ is *true* in a [Kripke model](../../kripke-models-for-iqc.md) $(W, \leq, \{\mathcal{A}_w\}_{w \in W})$ when $w, \vec{a} \Vdash \varphi$ for every $w \in W$ and every vector $\vec{a}$ of elements of the domain of $\mathcal{A}_w$ assigned to the free variables of $\varphi$. Then $\Sigma$ is undecidable: the predicate on $\mathbb{N}$ that holds of $n$ exactly when $n$ codes a formula in $\Sigma$ is not [decidable by a multi-stack machine](../../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md).

The page assumes that the formulas of the language of [$\mathbf{QInt}$](../quantified-intuitionistic-logic-qint.md) are coded by natural numbers through a coding computable in both directions: the code of a formula is computable from the formula, and from a number one can compute whether it codes a formula and, if it does, the formula.

## Remarks

The source states this result after the proof of Theorem 1 and notes that this proof in fact establishes it, a result that goes beyond Theorem 1 (p. 5). The page reads the source's truth in a model, which requires the formula to hold at every world $w$ under every assignment that sends all individual variables into $\delta(w)$ (Section 2, p. 3), as forcing under every assignment of elements of the domain to the free variables. The source fixes no coding of formulas; the page adds the coding and reads undecidability as the predicate on codes not being decidable by a multi-stack machine.

## Depends on

- [The two-variable fragment $\mathbf{QInt}(2)$](two-variable-fragment-qint-2.md)
- [Infinite fans](infinite-fan.md)
- [Kripke models for intuitionistic first-order logic](../../kripke-models-for-iqc.md)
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

- R. Kontchakov, A. Kurucz and M. Zakharyaschev, "Undecidability of first-order intuitionistic and modal logics with two variables", *Bulletin of Symbolic Logic* 11(3):428–438, 2005, doi:[10.2178/bsl/1122038996](https://doi.org/10.2178/bsl/1122038996); read in the authors' copy at <https://www.dcs.bbk.ac.uk/~roman/papers/expfo.pdf>, whose abstract is the journal's, and cited by its page numbers (1–11), since the journal version could not be opened: Section 2, p. 3 (truth in a model), the proof of Theorem 1, pp. 3–5, and the remark after it on infinite fans, p. 5.

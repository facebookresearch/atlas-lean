# Sets of two-variable formulas that contain $\mathbf{QInt}(2)$ and are true in all infinite fans are undecidable

Let $\Sigma$ be a set of [two-variable formulas](two-variable-fragment-qint-2.md) such that $\mathbf{QInt}(2) \subseteq \Sigma$ and every formula of $\Sigma$ is true in every [infinite fan](infinite-fan.md), where a formula $\varphi$ is *true* in a [Kripke model](../../kripke-models-for-iqc.md) $(W, \leq, \{\mathcal{A}_w\}_{w \in W})$ when $w, \vec{a} \Vdash \varphi$ for every $w \in W$ and every vector $\vec{a}$ of elements of the domain of $\mathcal{A}_w$ assigned to the free variables of $\varphi$. Then $\Sigma$ is undecidable: the predicate "$n$ codes a formula in $\Sigma$" on $\mathbb{N}$ is not [decidable by a multi-stack machine](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md).

The page assumes that the formulas of the language of [$\mathbf{QInt}$](../quantified-intuitionistic-logic-qint.md) are coded by natural numbers through a coding computable in both directions: the code of a formula is computable from the formula, and from a number one can compute whether it codes a formula and, if it does, the formula.

## Remarks

The source states, after the proof of Theorem 1: "It may be worth noting that in fact we have proved a statement somewhat more general than Theorem 1." and "Now let $\Sigma$ be a set of two-variable formulas such that $\mathbf{QInt(2)} \subseteq \Sigma$ and all formulas in $\Sigma$ are true in all infinite fans. Then $\Sigma$ is undecidable." (p. 5), where "We say that a formula $\varphi$ is *true in* $\mathfrak{M}$ if $(\mathfrak{M}, w) \models^{\mathfrak{a}} \varphi$ holds for every world $w \in W$ and every assignment $\mathfrak{a}$ in $\Delta$ such that $\mathfrak{a}(x) \in \delta(w)$ for all individual variables $x$." (p. 3). The page reads truth under every assignment into $\delta(w)$ as forcing under every assignment of elements of the domain to the free variables. The source fixes no coding of formulas; the page adds the coding and reads "undecidable" as the predicate on codes not being decidable by a multi-stack machine.

## Depends on

- [The two-variable fragment $\mathbf{QInt}(2)$](two-variable-fragment-qint-2.md)
- [Infinite fans](infinite-fan.md)
- [Kripke models for intuitionistic first-order logic](../../kripke-models-for-iqc.md)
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

- R. Kontchakov, A. Kurucz and M. Zakharyaschev, "Undecidability of first-order intuitionistic and modal logics with two variables", *Bulletin of Symbolic Logic* 11(3):428–438, 2005, doi:[10.2178/bsl/1122038996](https://doi.org/10.2178/bsl/1122038996); read in the authors' copy at <https://www.dcs.bbk.ac.uk/~roman/papers/expfo.pdf>, whose abstract is the journal's, and cited by its page numbers (1–11), since the journal version could not be opened: Section 2, p. 3 (truth in a model), the proof of Theorem 1, pp. 3–5, and the remark after it on infinite fans, p. 5.

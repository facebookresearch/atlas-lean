# Local consequence over standard Łukasiewicz Kripke models is decidable

Let $[0,1]_{\mathrm{Ł}}$ be the [standard MV-algebra](../modal-lukasiewicz-and-product-logics/standard-mv-algebra.md), and let $K_{\mathrm{Ł}}$ be the class of [safe](../modal-many-valued-logics/safe-kripke-model.md) $[0,1]_{\mathrm{Ł}}$-Kripke models. The source states (Corollary 4.5, p. 16) that the set of pairs $(\Gamma, \varphi)$ of a finite set $\Gamma$ of [many-valued modal formulas](../modal-many-valued-logics/modal-formula.md) and a formula $\varphi$ such that $\varphi$ follows locally from $\Gamma$ in $K_{\mathrm{Ł}}$, $\Gamma \vdash^l_{K_{\mathrm{Ł}}} \varphi$ in the notation of [local consequence](../modal-many-valued-logics/local-consequence.md), is decidable. Its printed proof has a gap: Corollary 4.3 and Lemma 4.4 (p. 15), steps 2 and 3 under `## Expansion`, do not hold as printed for models with a world that has no successor.

The page assumes that the propositional variables are $p_0, p_1, \dots$, one for each natural number. The page assumes that pairs $(\Gamma, \varphi)$, with $\Gamma$ given as a finite list, are coded by natural numbers through a Gödel numbering that is computable in both directions: the code of $p_i$ is computable from $i$; the code of a formula, of a finite list of formulas or of a pair is computable from the codes of its parts; and from a number one can compute whether it codes a pair, a list or a formula, which connective, modality or constant forms the formula, and the codes of its parts; a set of pairs is *decidable* when the set of their codes is [decidable by a multi-stack machine](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md).

## Remarks

The source's claims beyond the statement above. The source derives the result from results of Hájek (reference [21]) and Caicedo (reference [5]), and presents it as the first example it knows of a modal logic that is decidable although its transitive expansion is not (p. 3).

## Depends on

- [Bounded commutative integral residuated lattice](../modal-many-valued-logics/flew-algebra.md)
- [The standard MV-algebra](../modal-lukasiewicz-and-product-logics/standard-mv-algebra.md)
- [Safe many-valued Kripke model](../modal-many-valued-logics/safe-kripke-model.md)
- [Many-valued modal formula](../modal-many-valued-logics/modal-formula.md)
- [Local consequence in many-valued Kripke models](../modal-many-valued-logics/local-consequence.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Expansion

The source's proof (pp. 13–16) rests on four steps, none of which has a page:

1. Lemma 4.1 (p. 14), which the source cites from Hájek (reference [21], Lemma 3) and Caicedo (reference [5], Proposition 3.10): every standard first-order Łukasiewicz structure embeds in a witnessed one by a map that preserves the value of every first-order formula;
2. Lemma 4.2 and Corollary 4.3 (pp. 14–15): every $[0,1]_{\mathrm{Ł}}$-Kripke model embeds in a witnessed one by a map that preserves the value of every modal formula at every world, so that every local nonconsequence over $K_{\mathrm{Ł}}$ has a witnessed countermodel;
3. Lemma 4.4 (p. 15): $\Gamma \vdash^l_{K_{\mathrm{Ł}}} \varphi$ holds if and only if a consequence in finitary propositional Łukasiewicz logic holds between finitely many formulas computed from $\Gamma$ and $\varphi$;
4. the decidability of finitary propositional Łukasiewicz consequence, which the source cites from Hájek (reference [20]).

A witnessed model in the source's sense (Definition 2.4(2), p. 5) gives every world a successor, and steps 2 and 3, as printed, do not hold for models with a world that has no successor. Pages for them need forms that hold for such worlds, each on a settling source; the page on [witnessed countermodels to global consequence](../modal-lukasiewicz-and-product-logics/witnessed-countermodels.md) records the same issue for global consequence.

## Sources

- A. Vidal, "On transitive modal many-valued logics", *Fuzzy Sets and Systems* 407:97–114, 2021, [doi:10.1016/j.fss.2020.01.011](https://doi.org/10.1016/j.fss.2020.01.011); read as [arXiv:1904.01407v1](https://arxiv.org/abs/1904.01407v1), whose numbering and page numbers are used here: Section 1, p. 3, Section 2, pp. 3–5 (the standard MV algebra and the class $\mathbb{K}_{\mathrm{Ł}}$), and Section 4, pp. 13–16 (Lemmas 4.1, 4.2 and 4.4, Corollary 4.3 and Corollary 4.5).

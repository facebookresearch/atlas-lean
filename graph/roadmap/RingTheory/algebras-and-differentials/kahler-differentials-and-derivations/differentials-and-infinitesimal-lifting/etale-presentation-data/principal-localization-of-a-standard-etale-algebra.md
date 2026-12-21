# Principal localization preserves standard étaleness over the original base

Let $R\to S$ give the commutative ring $S$ a [standard étale presentation](a-chosen-standard-etale-presentation.md) over the commutative ring $R$, with both rings unital. For $s\in S$, let $S\to T$ exhibit $T$ as the localization of $S$ at the powers of $s$. Give $T$ its compatible $R$-algebra structure through $S$. Then $T$ also admits a standard étale presentation over $R$. The element being inverted belongs to $S$; it need not come from $R$.

## Sources

- The Stacks Project, *Commutative Algebra*, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Lemma 10.144.2(3), Tag 00UC](https://stacks.math.columbia.edu/tag/00UC), for a principal localization on the target of a standard étale map, retaining the original base.
- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Algebra.IsStandardEtale.of_isLocalizationAway](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Etale/StandardEtale.lean#L400 "Algebra.IsStandardEtale.of_isLocalizationAway").

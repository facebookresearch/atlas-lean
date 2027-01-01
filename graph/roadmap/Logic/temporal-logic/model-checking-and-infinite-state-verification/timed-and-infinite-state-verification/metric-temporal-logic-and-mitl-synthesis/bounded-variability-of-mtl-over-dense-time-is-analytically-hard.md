# Deciding bounded variability of MTL over dense time is Π¹₁-hard

All formulas are interpreted over timed words on $\mathbb R_{\ge 0}$ with the continuous semantics of [MTL](metric-temporal-logic.md), and on this page a *model* of $\varphi$ is a timed word over the finite set of the propositions that occur in $\varphi$ in which $\varphi$ holds at time $0$. So every position of a model carries a proposition of $\varphi$. [Variability](metric-temporal-logic.md) is that of timed words.

1. Let $v \in \mathbb N$ and let $V \ge 1$ be an integer. The set of MTL formulas $\varphi$ such that every model of $\varphi$ has variability bounded by $v/V$ is $\Pi^1_1$-hard.
2. The set of MTL formulas $\varphi$ for which there are $v \in \mathbb N$ and an integer $V \ge 1$ such that every model of $\varphi$ has variability bounded by $v/V$ is $\Pi^1_1$-hard.

In particular neither set is recursively enumerable or co-recursively enumerable, and neither lies in the arithmetical hierarchy. In item 1 the numbers $v$ and $V$ are fixed, so the problem with $v$ and $V$ in the input is $\Pi^1_1$-hard as well.

A formula without models satisfies both conditions; the difficulty of the problems comes from that case. A formula in which no proposition occurs has no model in the sense of this page. The restriction to the propositions of $\varphi$ matters: with events that carry only other propositions, every formula with a model would have models of arbitrarily large variability.

## Depends on

- [Metric temporal logic](metric-temporal-logic.md)
- [$\Pi^1_n$-hardness under injective reductions](../../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-hierarchy/is-analytical-pi-hard.md)

## Proof depends on

- [Satisfiability of MTL over dense time is Σ¹₁-hard](satisfiability-of-mtl-over-dense-time-is-analytically-hard.md)
- [MTL formulas whose models all have large or unbounded variability](mtl-formulas-forcing-large-variability.md)

## Expansion

A good expansion first compares the statement with Theorem 6 of Furia and Spoletini, which claims that the first problem is $\Pi^0_1$-complete, with membership in Lemma 7 and hardness in Lemma 8, and that the second is $\Sigma^0_2$-complete, with membership in Lemma 9 and hardness in Lemma 10 (not read; unverified). The statement above is incompatible with the two membership claims, since a $\Pi^1_1$-hard set lies in neither class. In that paper $V$ ranges over the whole time domain; with $V = 0$ every timed word has variability bounded by $1/0$, so the second problem is trivial as written there, while $V \ge 1$ on this page. The expansion then gives the two reductions from the unsatisfiable formulas separately.

## Remarks

The source's claims beyond the statement above. Furia and Spoletini note that results for dense time transfer to the pointwise semantics when past operators are available (Section 3, Remark 1, with the discussion in Section 7) (not read; unverified).

## Sources

- C. A. Furia and P. Spoletini, *Bounded Variability of Metric Temporal Logic*, in 21st International Symposium on Temporal Representation and Reasoning (TIME 2014), IEEE, 2014, 155–163, <https://doi.org/10.1109/TIME.2014.18>, Section 5.1, Theorem 6 and Lemmas 7–10, in the numbering of arXiv:1306.2141v2 (not read; unverified), for the two problems.

The main result, by a different reduction, is derived here.

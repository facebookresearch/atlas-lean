# BI is conservative over intuitionistic propositional logic

BI is a conservative extension of intuitionistic propositional logic: a judgement whose propositions use only the additive connectives, with its hypotheses combined by ";", is provable in NBI if and only if the corresponding sequent is provable in intuitionistic propositional logic with truth constant.

Fix a countable set $L$ of propositional letters. Call a [BI proposition](../formulas-and-bunches-of-bi.md) over $L$ *additive* if it is built from propositional letters in $L$ with the additive connectives $\top$, $\bot$, $\wedge$, $\vee$ and $\to$ only (no $\mathrm{I}$, $\ast$ or $\mathrel{-\!\!\ast}$); such propositions coincide with the formulas of [intuitionistic propositional logic with truth constant](natural-deduction-for-intuitionistic-propositional-logic-with-top.md) over $L$. For all $n \ge 1$ and all additive propositions $\varphi_1, \dots, \varphi_n, \varphi$,

$$
\varphi_1 ; \dots ; \varphi_n \vdash \varphi \text{ is provable in NBI} \iff \varphi_1, \dots, \varphi_n \vdash \varphi \text{ is provable in } \mathrm{NJ}_0.
$$

On the left, provability is in the [natural deduction system NBI](../natural-deduction-for-bi.md), and $\varphi_1 ; \dots ; \varphi_n$ is any parenthesization of the $n$ hypotheses under the additive bunch combiner ";" (all parenthesizations are coherently equivalent, so derivability does not depend on the bracketing). On the right, provability is in [natural deduction for intuitionistic propositional logic with truth constant](natural-deduction-for-intuitionistic-propositional-logic-with-top.md), with finite multiset antecedent $\varphi_1, \dots, \varphi_n$.

## Remarks

The source's claims beyond the statement above. O'Hearn and Pym remark that conservativity does not extend to multiplicative additive intuitionistic linear logic, because BI proves the distribution of $\wedge$ over $\vee$ ($\varphi \wedge (\psi \vee \chi) \vdash (\varphi \wedge \psi) \vee (\varphi \wedge \chi)$ and its converse) while that logic does not (O'Hearn and Pym, Section 2, remark after Proposition 3, p. 5 of the author copy). The companion conservativity statement for multiplicative intuitionistic linear logic is Proposition 3(2) of the same section; see [relations between NBI, LBI and multiplicative linear logic](../relations-between-nbi-lbi-and-mill.md).

## Depends on

- [Formulas and bunches of BI](../formulas-and-bunches-of-bi.md)
- [Natural deduction for BI](../natural-deduction-for-bi.md)
- [Natural deduction for intuitionistic propositional logic with truth constant](natural-deduction-for-intuitionistic-propositional-logic-with-top.md)

## Proof depends on

- [BI-algebras](../bi-algebras.md)
- [Soundness of NBI for BI-algebras](soundness-of-nbi-for-bi-algebras.md)
- [Kripke models for intuitionistic propositional logic with truth constant](kripke-models-for-intuitionistic-propositional-logic-with-top.md)
- [Kripke completeness of intuitionistic propositional logic with truth constant](kripke-completeness-of-intuitionistic-propositional-logic-with-top.md)

## Sources

- P. W. O'Hearn and D. J. Pym, "The logic of bunched implications", *The Bulletin of Symbolic Logic* 5(2) (1999), 215–244, <https://doi.org/10.2307/421090>, author copy read from the first author's publication page, <http://www0.cs.ucl.ac.uk/staff/p.ohearn/papers/BI.pdf>: Section 2, Proposition 3(1) and the remark after Proposition 3 (p. 5), and Section 3, paragraph after Proposition 4 (p. 6).

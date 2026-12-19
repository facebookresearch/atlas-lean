# BI is conservative over multiplicative intuitionistic linear logic

BI is a conservative extension of multiplicative intuitionistic linear logic (MILL): a judgement whose propositions use only the multiplicative connectives, with its hypotheses combined by ",", is provable in BI if and only if the translated sequent is provable in MILL.

Call a [BI proposition](../formulas-and-bunches-of-bi.md) *multiplicative* if it is built from propositional letters with the multiplicative connectives $\mathrm{I}$, $\ast$ and $\mathrel{-\!\!\ast}$ only (no $\top$, $\bot$, $\wedge$, $\vee$ or $\to$). Define the translation $(-)^\ast$ from multiplicative BI propositions to formulas of [multiplicative intuitionistic linear logic](multiplicative-intuitionistic-linear-logic.md) recursively by $p^\ast = p$ for every propositional letter $p$, $\mathrm{I}^\ast = \mathrm{I}$, $(\varphi \ast \psi)^\ast = \varphi^\ast \otimes \psi^\ast$ and $(\varphi \mathrel{-\!\!\ast} \psi)^\ast = \varphi^\ast \multimap \psi^\ast$.

For all $n \ge 1$ and all multiplicative BI propositions $\varphi_1, \dots, \varphi_n, \varphi$,

$$
\varphi_1 , \dots , \varphi_n \vdash \varphi \ \text{ is provable in NBI} \iff \varphi_1^\ast , \dots , \varphi_n^\ast \vdash \varphi^\ast \ \text{ is provable in MILL}.
$$

On the left, provability is in the [natural deduction system NBI](../natural-deduction-for-bi.md), and $\varphi_1 , \dots , \varphi_n$ is a multiplicative [bunch](../formulas-and-bunches-of-bi.md) built from $\varphi_1, \dots, \varphi_n$ with "," (associativity of "," makes the bracketing irrelevant up to coherent equivalence). On the right, provability is in [MILL](multiplicative-intuitionistic-linear-logic.md), with the finite multiset $[\varphi_1^\ast, \dots, \varphi_n^\ast]$ as antecedent.

## Depends on

- [Formulas and bunches of BI](../formulas-and-bunches-of-bi.md)
- [Natural deduction for BI](../natural-deduction-for-bi.md)
- [Multiplicative intuitionistic linear logic](multiplicative-intuitionistic-linear-logic.md)

## Proof depends on

None.

## Informally uses

- [Categorical semantics of BI](../categorical-semantics-of-bi.md)

## Remarks

The source's claims beyond the statement above. O'Hearn and Pym remark that conservativity does not extend to MAILL (MILL extended with additive conjunction and disjunction), because BI proves the distribution of $\wedge$ over $\vee$, $\varphi \wedge (\psi \vee \chi) \vdash (\varphi \wedge \psi) \vee (\varphi \wedge \chi)$ and its converse, using ";" alone, whereas MAILL does not admit distribution (Section 2, remark after Proposition 3, p. 5 of the author copy). They also state that preservation of closed structure by the Yoneda embedding yields conservativity of BI over MILL not only at the level of provability but also for the categorical semantics of proofs (Section 3.1, p. 8 of the author copy), citing Day 1974 (not read; unverified).

## Sources

- P. W. O'Hearn and D. J. Pym, "The Logic of Bunched Implications", *The Bulletin of Symbolic Logic* 5(2) (1999), 215-244, <https://doi.org/10.2307/421090>; author copy read from the first author's publication page, <http://www0.cs.ucl.ac.uk/staff/p.ohearn/papers/BI.pdf> (21 pp.; numbering of the author copy): Section 2 (multiplicative connectives, p. 4; Proposition 3(2) and the remark after Proposition 3, p. 5) and Section 3.1 (p. 8).

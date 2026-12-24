# Soundness of NBI for BI-algebras

The natural deduction system NBI is sound for BI-algebras: every single-formula judgement $\varphi \vdash \psi$ provable in NBI satisfies $[\![\varphi]\!]_A \le [\![\psi]\!]_A$ in every BI-algebra $A$ under every interpretation.

Fix a countable set $L$ of propositional letters. For all [BI propositions](../formulas-and-bunches-of-bi.md) $\varphi$ and $\psi$ over $L$, if the judgement $\varphi \vdash \psi$ (with single-formula antecedent bunch $\varphi$) is provable in the [natural deduction system NBI](../natural-deduction-for-bi.md), then

$$
[\![\varphi]\!]_A \le [\![\psi]\!]_A
$$

for every [BI-algebra](../bi-algebras.md) $A$ and every interpretation $[\![-]\!]_A$ in $A$.

## Depends on

- [Formulas and bunches of BI](../formulas-and-bunches-of-bi.md)
- [Natural deduction for BI](../natural-deduction-for-bi.md)
- [BI-algebras](../bi-algebras.md)

## Proof depends on

None.

## Sources

- D. J. Pym, P. W. O'Hearn and H. Yang, "Possible worlds and resources: the semantics of BI", *Theoretical Computer Science* 315(1) (2004), 257–305, <https://doi.org/10.1016/j.tcs.2003.11.020>, author copy dated 29 November 2002, <https://www.cantab.net/users/david.pym/POY-resource-tcs.pdf>: Section 3.1, Lemma 1 and Theorem 2 (p. 7).

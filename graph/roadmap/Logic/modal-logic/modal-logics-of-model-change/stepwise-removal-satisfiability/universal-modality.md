# The universal modality of stepwise removal logic

For a formula $\varphi$ of the [modal logic of stepwise removal](../modal-logic-of-stepwise-removal.md), with any set of relation indices, $\mathsf U\varphi$ is the formula

$$
\mathsf U\varphi = \varphi \wedge [-\neg\varphi]\bot,
$$

where $[-\alpha]\beta = \neg\langle -\alpha\rangle\neg\beta$ is the [dual of removal](../all-removals.md) and $\alpha \wedge \beta$ abbreviates $\neg(\neg\alpha \vee \neg\beta)$.

## Remarks

The source introduces it among the notions the language defines: "let $\mathsf{U}$ be the universal modality (i.e., $\mathsf{U}\varphi = \varphi\wedge [-\neg\varphi]\bot$)" (Section 2, p. 4), for the language of its Definition 2.1, of which it says "Dual modal operators $\Box, [-\varphi]$ are defined as usual." (p. 4). The page adds the definition for every set of relation indices: the source gives it for the single diamond of Definition 2.1 and uses it with two diamonds in the proof of Theorem 5.3 (p. 23). The page also adds the reading of $\wedge$, which the source does not define from its primitive connectives $\neg$ and $\vee$.

## Depends on

- [Modal logic of stepwise removal](../modal-logic-of-stepwise-removal.md)
- [Formula](../formula-2.md)
- [All Removals](../all-removals.md)

## Sources

- J. van Benthem, K. Mierzewski and F. Zaffora Blando, "The modal logic of stepwise removal", *The Review of Symbolic Logic* 15(1):36–63, 2022, doi:10.1017/S1755020320000258; read as [arXiv:2103.05117v1](https://arxiv.org/abs/2103.05117v1), whose numbering and page numbers are used here: Section 2, p. 4 (Definition 2.1 and the definable notions), and the proof of Theorem 5.3, Section 5.2, p. 23.

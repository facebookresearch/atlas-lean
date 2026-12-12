# The arbitrary box of a boolean

**Lemma (Balbiani et al.).** For every propositional formula $\varphi$, the formula $\Box\varphi \leftrightarrow \varphi$ of [APAL](../../quantified-public-announcement-logics.md) holds at every world of every S5 epistemic model.

**Proof.** A public announcement keeps the world it is made at and does not change the valuation there, so a propositional formula keeps its truth value: $[\chi]\varphi \leftrightarrow (\chi \to \varphi)$. Taking $\chi = \top$ gives $\Box\varphi \to \varphi$. Conversely, if $\varphi$ holds at $s$, then $[\chi]\varphi$ holds at $s$ for every $\chi$, so $\Box\varphi$ holds.

## Depends on

- [Arbitrary, group and coalition announcement logics](../../quantified-public-announcement-logics.md)
- [Epistemic models](../../model.md)
- [Is S5](../../is-s5.md)

## Sources

- P. Balbiani, A. Baltag, H. van Ditmarsch, A. Herzig, T. Hoshi and T. de Lima, "'Knowable' as 'known after an announcement'", *Review of Symbolic Logic* 1(3):305–334, 2008, doi:10.1017/S1755020308080210; read in the [authors' copy](https://personal.us.es/hvd/pubs/journalarbitrary.pdf), whose locators these are: Proposition 17, item 1, and its proof in dual form (authors' copy pp. 11–12).

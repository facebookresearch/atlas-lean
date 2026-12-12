# The arbitrary box over a boolean disjunct

**Lemma (Balbiani et al.).** For every propositional formula $\varphi$ and every formula $\psi$ of [APAL](../../quantified-public-announcement-logics.md), the formula $\Box(\varphi \vee \psi) \leftrightarrow (\varphi \vee \Box\psi)$ holds at every world of every S5 epistemic model.

**Proof.** In dual form the claim is $\Diamond(\varphi \wedge \psi) \leftrightarrow (\varphi \wedge \Diamond\psi)$, where $\Diamond = \neg\Box\neg$ and $\varphi$ is again propositional.

- From left to right: $\Diamond$ distributes over $\wedge$ in this direction, and [$\Diamond\varphi \leftrightarrow \varphi$ for propositional $\varphi$](arbitrary-box-of-a-boolean.md).
- From right to left: $\varphi$ gives $\Box\varphi$ by the same lemma. If some announcement $\chi$ true at $s$ makes $\psi$ true at $s$, it also leaves $\varphi$ true there, so $\langle\chi\rangle(\varphi \wedge \psi)$ holds.

## Depends on

- [Arbitrary, group and coalition announcement logics](../../quantified-public-announcement-logics.md)
- [Epistemic models](../../model.md)
- [Is S5](../../is-s5.md)

## Proof depends on

- [The arbitrary box of a boolean](arbitrary-box-of-a-boolean.md)

## Sources

- P. Balbiani, A. Baltag, H. van Ditmarsch, A. Herzig, T. Hoshi and T. de Lima, "'Knowable' as 'known after an announcement'", *Review of Symbolic Logic* 1(3):305–334, 2008, doi:10.1017/S1755020308080210; read in the [authors' copy](https://personal.us.es/hvd/pubs/journalarbitrary.pdf), whose locators these are: Proposition 17, item 4, and its proof in dual form (authors' copy pp. 11–12).

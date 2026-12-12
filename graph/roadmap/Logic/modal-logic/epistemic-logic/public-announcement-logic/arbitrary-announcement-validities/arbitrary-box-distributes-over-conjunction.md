# The arbitrary box distributes over conjunction

**Lemma (Balbiani et al.).** For all formulas $\varphi, \psi$ of [APAL](../../quantified-public-announcement-logics.md), the formula $\Box(\varphi \wedge \psi) \leftrightarrow (\Box\varphi \wedge \Box\psi)$ holds at every world of every S5 epistemic model.

**Proof.** At a world $s$, $\Box(\varphi \wedge \psi)$ holds exactly when $[\chi](\varphi \wedge \psi)$ holds at $s$ for every epistemic $\chi$. For each $\chi$, $[\chi](\varphi \wedge \psi)$ is equivalent to $[\chi]\varphi \wedge [\chi]\psi$, since both say that if $\chi$ holds at $s$ then $\varphi$ and $\psi$ hold at $s$ in the restriction to the $\chi$-worlds. Quantifying over $\chi$ gives $\Box\varphi \wedge \Box\psi$.

## Depends on

- [Arbitrary, group and coalition announcement logics](../../quantified-public-announcement-logics.md)
- [Epistemic models](../../model.md)
- [Is S5](../../is-s5.md)

## Sources

- P. Balbiani, A. Baltag, H. van Ditmarsch, A. Herzig, T. Hoshi and T. de Lima, "'Knowable' as 'known after an announcement'", *Review of Symbolic Logic* 1(3):305–334, 2008, doi:10.1017/S1755020308080210; read in the [authors' copy](https://personal.us.es/hvd/pubs/journalarbitrary.pdf), whose locators these are: Definition 5 (the semantics, authors' copy p. 5) and Proposition 7, item 1 (p. 7), which the source proves by direct appeal to the semantics.

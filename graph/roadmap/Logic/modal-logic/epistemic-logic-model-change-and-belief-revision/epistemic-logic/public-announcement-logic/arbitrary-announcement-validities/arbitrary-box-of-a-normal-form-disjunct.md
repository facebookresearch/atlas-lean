# The arbitrary box of a normal-form disjunct

**Lemma (Balbiani et al.).** Let $a$ be an agent and $\varphi_0, \dots, \varphi_n$ propositional formulas. Then the [APAL](../../quantified-public-announcement-logics.md) formula

$$
\Box(\hat K_a\varphi_0 \vee K_a\varphi_1 \vee \dots \vee K_a\varphi_n) \leftrightarrow (\varphi_0 \vee K_a(\varphi_0 \vee \varphi_1) \vee \dots \vee K_a(\varphi_0 \vee \varphi_n))
$$

holds at every world of every S5 epistemic model. Here $\hat K_a\psi$ abbreviates $\neg K_a\neg\psi$.

**Proof.** In dual form the claim is $\Diamond(K_a\varphi_0 \wedge \hat K_a\varphi_1 \wedge \dots \wedge \hat K_a\varphi_n) \leftrightarrow \varphi_0 \wedge \hat K_a(\varphi_0 \wedge \varphi_1) \wedge \dots \wedge \hat K_a(\varphi_0 \wedge \varphi_n)$.

- From left to right: suppose an epistemic announcement $\chi$ true at $s$ makes $K_a\varphi_0$ and each $\hat K_a\varphi_i$ true at $s$ in the restriction. Then $\varphi_0$ holds at $s$, and each $\varphi_i$ holds at some $a$-accessible world $t$ of the restriction, where $\varphi_0$ also holds. The $\varphi_i$ are propositional, so these facts hold in the original model.
- From right to left: announce $\varphi_0$. The world $s$ survives, $K_a\varphi_0$ holds there in the restriction, and each witness to $\hat K_a(\varphi_0 \wedge \varphi_i)$ survives too.

The source writes out the case $n = 1$; the general case is the same argument for each $i$.

## Depends on

- [Arbitrary, group and coalition announcement logics](../../quantified-public-announcement-logics.md)
- [Epistemic models](../../model.md)
- [Is S5](../../is-s5.md)

## Sources

- P. Balbiani, A. Baltag, H. van Ditmarsch, A. Herzig, T. Hoshi and T. de Lima, "'Knowable' as 'known after an announcement'", *Review of Symbolic Logic* 1(3):305–334, 2008, doi:10.1017/S1755020308080210; read in the [authors' copy](https://personal.us.es/hvd/pubs/journalarbitrary.pdf), whose locators these are: Proposition 17, item 5, and its proof for $n = 1$ in dual form (authors' copy pp. 11–12).

# Jeřábek's primitive-order variant of Robinson's theory R

**Definition (Jeřábek, Definition 2.8).** Write $\mathsf R_{\mathrm J}$ for the variant of $\mathsf R$ in the language $\{0,\operatorname{succ},+,\cdot,<\}$ with primitive order symbol $<$. For each $n\in\mathbb N$, let $\underline n=\operatorname{succ}^{n}(0)$, where the superscript denotes iteration. For every $n,m\in\mathbb N$, the theory has the axioms

$$\underline n+\underline m=\underline{n+m},\qquad \underline n\cdot\underline m=\underline{nm}.$$

For every $n\in\mathbb N$, it also has the axiom

$$\forall x\,\left(x<\underline n\leftrightarrow\bigvee_{i=0}^{n-1}x=\underline i\right).$$

At $n=0$ the disjunction is empty, so the order axiom states that no element is below $\underline 0$.

## Depends on

- [Numerals](../../../../first-order-logic/peano-arithmetic-and-robinson-s-q/numeral.md)

## Sources

- E. Jeřábek, "Recursive functions and existentially closed structures", *Journal of Mathematical Logic* 20(1):2050002, 2020, doi:10.1142/S0219061320500026; [arXiv:1710.09864v2](https://arxiv.org/abs/1710.09864v2), Section 2.3, p. 9, Definition 2.8, axioms (2)–(4).

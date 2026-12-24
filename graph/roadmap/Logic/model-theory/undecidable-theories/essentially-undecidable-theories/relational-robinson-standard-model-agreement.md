# Standard-model soundness and bounded numerical completeness for relational Robinson arithmetic

Let $\mathcal N$ be the standard structure for $\mathrm R^{\sim}$. For a formula $\varphi$ whose free variables are $x_1,\ldots,x_r$, write $\mathcal N\models\varphi[a_1,\ldots,a_r]$ for satisfaction at the assignment $x_i=a_i$, and $\varphi(\overline{a_1},\ldots,\overline{a_r})$ for simultaneous substitution of the corresponding numerals for those variables. Here $r\geq0$ and each $a_i\in\mathbb N$. If $r=0$, the assignment and substitution are empty.

**Soundness.** If $\mathrm R^{\sim}\vdash_{\mathrm{QL}_0}\varphi$, then $\mathcal N\models\varphi[a_1,\ldots,a_r]$ for every such assignment.

**Numerical completeness in the bounded arithmetic fragment.** Let $\theta$ be built from the arithmetic atoms $s=t$, $s\leq t$, $A(s,t,u)$, and $M(s,t,u)$, for terms $s,t,u$, using $\neg$, $\wedge$, $\vee$, and the bounded quantifiers. If $\varphi$ is either $\theta$ or $(\exists y)\theta$ for a variable $y$, then for every assignment to the free variables of $\varphi$,

$$
\mathcal N\models\varphi[a_1,\ldots,a_r]
\quad\Longleftrightarrow\quad
\mathrm R^{\sim}\vdash_{\mathrm{QL}_0}\varphi(\overline{a_1},\ldots,\overline{a_r}).
$$

## Depends on

- [Relational Robinson arithmetic over QL0](relational-robinson-arithmetic-over-ql0.md)

## Proof depends on

None.

## Sources

- Guillermo Badia, Petr Cintula, Petr Hájek, and Andrew Tedder, "How Much Propositional Logic Suffices for Rosser’s Essential Undecidability Theorem?", arXiv:2006.12275v1, <https://arxiv.org/abs/2006.12275v1>, Section 4, Proposition 3 (soundness), Theorem 4 (numerical instances of existential formulas), and Proof 4.1 (the induction on bounded formulas).

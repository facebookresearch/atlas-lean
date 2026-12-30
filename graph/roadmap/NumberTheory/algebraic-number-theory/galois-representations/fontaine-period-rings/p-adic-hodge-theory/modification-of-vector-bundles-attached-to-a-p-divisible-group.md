# The modification of vector bundles attached to a p-divisible group over O_C

Let $C$ be a complete algebraically closed nonarchimedean extension of $\mathbb Q_p$, with ring of integers $\mathcal O_C$ and tilt $C^\flat$. Let $X$ be the [Fargues–Fontaine curve](../../../../../AlgebraicGeometry/nonarchimedean-geometry/fargues-fontaine-curves/README.md) attached to $C^\flat$, with the point $\infty$ given by the untilt $C$ and the inclusion $i_\infty:\{\infty\}\to X$. For a [p-divisible group](../../../../../AlgebraicGeometry/abelian-varieties/deformations-and-p-divisible-groups/p-divisible-group.md) $H$ over $\mathcal O_C$ with Tate module $T(H)$ write $\mathcal E_H=\mathcal E(H_0)$ for the [vector bundle of its reduction](vector-bundle-of-a-p-divisible-group-over-o-c-mod-p.md) $H_0$ over $\mathcal O_C/p$ and $\mathcal F_H=\mathcal O_X\otimes_{\mathbb Z_p}T(H)$. Let $G$ be a $p$-divisible group over $\mathcal O_C$.

1. There is an exact sequence of coherent sheaves on $X$

    $$
    0\to\mathcal F_G\to\mathcal E_G\to i_{\infty*}(\operatorname{Lie}G\otimes C)\to0 .
    $$

2. The adjunction morphism $\mathcal E_G\to i_{\infty*}i_\infty^*\mathcal E_G$ induces the quasi-logarithm on global sections.
3. After a trivialisation of $\mathbb Z_p(1)$, the composite $(\mathcal E_{G^\vee})^\vee\to(\mathcal F_{G^\vee})^\vee\cong\mathcal F_G\to\mathcal E_G\cong(\mathcal E_{G^\vee})^\vee\otimes_{\mathcal O_X}\mathcal O_X(1)$ is multiplication by $t=\log([\epsilon])\in H^0(X,\mathcal O_X(1))$, which vanishes at $\infty$.

From these the exactness of the Hodge–Tate sequence of $G$ after inverting $p$ can be reproved; that sequence is not part of this page.

## Depends on

- [The vector bundle of a p-divisible group over O_C/p](vector-bundle-of-a-p-divisible-group-over-o-c-mod-p.md)
- [Crystalline representations](crystalline-representations.md), for $B_{\mathrm{cris}}^+$ and the element $t$

## Proof depends on

- [Vector bundles on the Fargues–Fontaine curve of C](vector-bundles-on-the-fargues-fontaine-curve-of-c.md), item 2, with the case of $\mu_{p^\infty}$, for item 1
- [The vector bundle of a p-divisible group over O_C/p](vector-bundle-of-a-p-divisible-group-over-o-c-mod-p.md)

## Expansion

- Item 3 is reduced in the source to $T\otimes_{\mathbb Z_p}\mathbb Q_p/\mathbb Z_p$; that case needs a page.
- Source check: the statement and the proof at the places below.

## Sources

- P. Scholze and J. Weinstein, "Moduli of p-divisible groups", Cambridge J. Math. 1 (2013), 145–237, arXiv:1211.6357 (version 2): Proposition 5.1.6 and its proof, p. 51; Corollary 5.1.2.
- L. Fargues, A. Genestier, V. Lafforgue, *L'isomorphisme entre les tours de Lubin–Tate et de Drinfeld*, Progr. Math. 262, Birkhäuser, 2008: Chapter II, Appendix C, as cited by Scholze–Weinstein, for the exactness of the Hodge–Tate sequence after inverting $p$.

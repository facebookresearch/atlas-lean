# Kurosh system

Let $(G_\alpha)_{\alpha\in A}$ be a family of groups, let $G=\ast_{\alpha\in A}G_\alpha$ be their [free product](free-product.md), and let $H$ be a [subgroup](../../group-basics/subgroup.md) of $G$. A *Kurosh system* for $H$ in $G$ is a family $\{D_\alpha,T_\alpha\mid\alpha\in A\}$ in which each $T_\alpha$ is a right transversal of $H$ in $G$, whose representative of a coset $Hg$ is written $\alpha(Hg)$, with $\alpha(H)=1$, and each $D_\alpha$ is a system of representatives $\alpha(HgG_\alpha)$ of the double cosets $H\backslash G/G_\alpha$, such that, writing $\ell$ for syllable length in normal form (and $\ell(S)$ for the least syllable length of an element of a subset $S$), and saying that a nonidentity element ends in the syllable $\beta$ when the last factor of its normal form lies in $G_\beta$:

1. if $g=\alpha(HgG_\alpha)$, then $g=\alpha(Hg)$;
2. $\alpha(HgG_\alpha)$ is $1$ or ends in a syllable $\beta\neq\alpha$;
3. if $Hx\subseteq HgG_\alpha$ and $\alpha(HgG_\alpha)=g$, then $\alpha(Hx)\in gG_\alpha$;
4. if $1\neq g=\alpha(HgG_\alpha)$ ends in the syllable $\beta$, then $\beta(Hg)=g$;
5. $\ell(\alpha(HgG_\alpha))=\ell(HgG_\alpha)$.

## Depends on

- [Free product of monoids and groups](free-product.md)
- [Subgroup](../../group-basics/subgroup.md)

## Proof depends on

None.

## Sources

- Luis Ribes and Benjamin Steinberg, *A wreath product approach to classical subgroup theorems*, L’Enseignement Mathématique 56 (2010), 49–72, [publisher text](https://ems.press/content/serial-article-files/44207?nt=1), §4.1 and Definition 4.2.1, p. 60.

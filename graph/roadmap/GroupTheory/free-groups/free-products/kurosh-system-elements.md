# Elements associated to a Kurosh system

Let $G=\ast_{\alpha\in A}G_\alpha$ be a [free product of groups](free-product.md), let $H$ be a [subgroup](../../group-basics/subgroup.md) of $G$, and fix a [Kurosh system](kurosh-system.md) $\{D_\alpha,T_\alpha\mid\alpha\in A\}$. Write the right cosets of $H$ as $\{H_i\mid i\in I\}$, with $1\in I$ and $H_1=H$. Write $\alpha(H_i)$ for the representative of $H_i$ in $T_\alpha$ and $\alpha(HgG_\alpha)$ for the representative of $HgG_\alpha$ in $D_\alpha$, and fix $\alpha_0\in A$.

For $\alpha\in A$, $i\in I$ and $x\in G_\alpha$, put

$$
y_{i,x}=\alpha(H_i)x\alpha(H_ix)^{-1},
\qquad
z_{i,\alpha}=\alpha(H_i)\alpha_0(H_i)^{-1}.
$$

When $H_i=Hg$, also write $y_{Hg,x}$ and $z_{Hg,\alpha}$. These elements belong to $H$, and $z_{1,\alpha}=z_{i,\alpha_0}=1$.

The following statements hold for all indicated indices:

1. If $x_1,x_2\in G_\alpha$ and $H_ix_1=H_j$, then $y_{i,x_1}y_{j,x_2}=y_{i,x_1x_2}$.
2. If $x\in G_\alpha$, $u=\alpha(HuG_\alpha)$ and $H_i\subseteq HuG_\alpha$, then $y_{i,x}\in uG_\alpha u^{-1}\cap H$.
3. If $u=\alpha(HuG_\alpha)$ and $h\in uG_\alpha u^{-1}\cap H$, then $h=y_{Hu,x}$ for some $x\in G_\alpha$.
4. If $1\ne u=\alpha(HuG_\alpha)$ ends in a $\beta$-syllable, then $z_{Hu,\alpha}=z_{Hu,\beta}$.

## Depends on

- [Kurosh system](kurosh-system.md)
- [Free product of monoids and groups](free-product.md)
- [Subgroup](../../group-basics/subgroup.md)

## Proof depends on

None.

## Expansion

- Define the *last syllable* of a nonidentity element $g=g_1\cdots g_m$ of $G=\ast_{\alpha\in A}G_\alpha$, written in normal form, as the index $\alpha$ with $g_m\in G_\alpha$; then $g$ *ends in the syllable* $\alpha$ (Ribes and Steinberg, 2010, §4.1, p. 60).
- Prove that every nonidentity element of a free product has a unique reduced expression with nonidentity syllables from alternating factors (used without proof in Ribes and Steinberg, 2010, §4.1, citing R. C. Lyndon and P. E. Schupp, *Combinatorial group theory*, Springer, 1977, Chapter IV).

## Sources

- Luis Ribes and Benjamin Steinberg, *A wreath product approach to classical subgroup theorems*, L’Enseignement Mathématique 56 (2010), 49–72, [publisher text](https://ems.press/content/serial-article-files/44207?nt=1), §4.2, notation preceding Proposition 4.2.3 and Proposition 4.2.3.

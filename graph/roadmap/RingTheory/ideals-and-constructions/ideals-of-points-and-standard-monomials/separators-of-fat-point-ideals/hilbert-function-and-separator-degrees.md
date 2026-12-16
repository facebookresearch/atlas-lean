# The Hilbert-function drop records the separator degrees

Let $R=k[x_0,\ldots,x_n]$ be standard graded, with $k$ algebraically closed of characteristic zero and $n\ge1$. Let $Z=\sum_j m_jP_j$ be a finite collection of distinct projective points with positive multiplicities. Write $I_Z=\bigcap_j I(P_j)^{m_j}$ for its homogeneous ideal. Fix $P_i$ and obtain $Z'$ by lowering $m_i$ by one; if it reaches zero, that point disappears from the support.

Choose homogeneous forms $F_j\in I_{Z'}\setminus I_Z$ whose classes minimally generate $I_{Z'}/I_Z$ as an ideal in $R/I_Z$. Sort their degrees into the tuple $(d_1,\ldots,d_\nu)$, with $d_1\le\cdots\le d_\nu$ and $\nu=\deg Z-\deg Z'$. This tuple is independent of the choice of minimal separators. It is denoted by $\deg_Z(P_i)$.

For $Y=Z$ or $Z'$, set $H_Y(t)=\dim_k(R/I_Y)_t$ for $t\ge0$ and $H_Y(t)=0$ for $t<0$. Write $\Delta H_Y(t)=H_Y(t)-H_Y(t-1)$. Then for every integer $t\ge0$,

$$\Delta H_{Z'}(t)=\Delta H_Z(t)-\#\{j\in\{1,\ldots,\nu\}:d_j=t\}.$$

The count is over indices: if three separators have the same degree, all three contribute at that degree. This is a formula for the first difference, not for $H_{Z'}(t)$ itself.

## Depends on

- [Minimal generators after lowering one point multiplicity](minimum-number-of-generators.md), for the one-step change of point ideal, homogeneous separators and the meaning of minimality.
- [Quotient Grading](../../../commutative-rings/homogeneous-ideals-and-their-radicals/quotient-grading.md) and [Hilbert polynomial of a finitely generated graded module](../../../local-rings/graduate-commutative-algebra/filtrations-and-hilbert-functions/hilbert-polynomial-graded-module.md), for homogeneous pieces and the Hilbert function as their dimensions over $k$.
- Guardo–Marino–Van Tuyl, §2 (p. 3) and Definition 3.8 (p. 7), for the first-difference convention and the sorted separator degrees.

## Proof depends on

- Lemma 3.6 (pp. 6–7): for any minimal set of separators, the dimension of $(I_{Z'}/I_Z)_t$ counts those of degree **at most** $t$. These counts for all $t\ge0$ determine the sorted tuple, as used in Theorem 3.7 (p. 7).
- The degree-$t$ exact sequence in the proof of Theorem 4.1 (p. 9) has kernel $(I_{Z'}/I_Z)_t$ and maps $(R/I_Z)_t$ onto $(R/I_{Z'})_t$. Additivity of dimension in that sequence relates the two Hilbert functions.

## Expansion

Formalize Theorems 3.7 (p. 7) and 4.1 (p. 9) using the cumulative count of Lemma 3.6. Allow repeated entries and include $t=0$.

## Sources

- Elena Guardo, Lucia Marino and Adam Van Tuyl, [*Separators of fat points in $\mathbb P^n$*](https://doi.org/10.1016/j.jalgebra.2010.07.008), *Journal of Algebra* **324** (2010), no. 7, 1492–1512. Locators refer to [arXiv:0902.3030v2](https://arxiv.org/pdf/0902.3030v2): §1, p. 1; §2, p. 3; Convention 3.1 and Definition 3.2, p. 4; Lemma 3.6, pp. 6–7; Theorem 3.7 and Definition 3.8, p. 7; Theorem 4.1 and proof, p. 9.

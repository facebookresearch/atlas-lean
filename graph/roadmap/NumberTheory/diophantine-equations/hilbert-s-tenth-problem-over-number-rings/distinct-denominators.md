# Denominators of nontrivial multiples are distinct

Let $F\subseteq K$ be number fields and let $E$ be an [elliptic curve](../../../AlgebraicGeometry/algebraic-curves/elliptic-curve-weierstrass.md) defined over $F$ whose [Mordell–Weil ranks](../../arithmetic-geometry/mordell-weil-rank-of-an-elliptic-curve.md) over $F$ and $K$ are both one. Fix the model $y^2=x^3+ax+b$ with $a,b\in\mathcal O_F$; let $O$ be its point at infinity and $x$ its chosen coordinate function. For each nonzero prime ideal $\mathfrak p$ of $\mathcal O_K$, let $K_{\mathfrak p}$ and $\mathcal O_{\mathfrak p}$ be the completions of $K$ and $\mathcal O_K$. Let $E_0(K_{\mathfrak p})$ consist of points whose reduction is smooth on the reduced projective cubic. Choose a positive integer $r$ divisible by the order of the torsion subgroup of $E(K)$, the index $[E(K):E(F)]$, and each index $[E(K_{\mathfrak p}):E_0(K_{\mathfrak p})]$ at a prime where the reduced cubic is singular, and write $rE(K)$ for the image of multiplication by $r$ on $E(K)$.

For $u\in K^\times$, the denominator ideal in the [ring of integers](../../algebraic-number-theory/number-fields-embeddings/ring-of-integers.md) $\mathcal O_K$ is $\operatorname{den}(u)=\{b\in\mathcal O_K:bu\in\mathcal O_K\}$. Ideal divisibility $I\mid J$ means $J\subseteq I$; an element as a divisor denotes its principal ideal. Write $N_{K/\mathbb{Q}}(I)=\#(\mathcal O_K/I)$ for the absolute norm of a nonzero integral ideal $I$.

For a place $v$, set $\|u\|_v=q^{-v(u)}$ at a finite place with residue field of size $q$ and integer-valued valuation, use the usual absolute value at a real place, and its square at a complex place; set $\|0\|_v=0$. Put $h(u)=\sum_v\log\max\{\|u\|_v,1\}$. For a point $Q$ of infinite order, use the normalization $\hat h(Q)=\lim_{j\to\infty}4^{-j}h(x(2^jQ))$.

The following holds if $r$ is sufficiently large: if $P \in rE(K)\setminus\{O\}$ and $m \in \mathbb{Z}\setminus\{-1,0,1\}$, then

$$
\log N_{K/\mathbb{Q}}\operatorname{den}(x(mP))
\ge \frac{9}{10}m^2\log N_{K/\mathbb{Q}}\operatorname{den}(x(P))
>0.
$$

In particular, $\operatorname{den}(x(mP))\ne\operatorname{den}(x(P))$ and $\operatorname{den}(x(P))\ne(1)$.

## Depends on

- [Elliptic curve in Weierstrass form](../../../AlgebraicGeometry/algebraic-curves/elliptic-curve-weierstrass.md)
- [Integral closure of ℤ in a field and the ring of integers of a number field](../../algebraic-number-theory/number-fields-embeddings/ring-of-integers.md)
- [Mordell–Weil rank of an elliptic curve](../../arithmetic-geometry/mordell-weil-rank-of-an-elliptic-curve.md)

## Proof depends on

None.

## Expansion

- Prove that $rE(K)\subseteq E(F)$ for the specified choice of $r$ (stated without proof in Poonen, Section 2, paragraph following Lemma 6).
- Prove that $rE(K)$ is an infinite [cyclic group](../../../GroupTheory/group-basics/cyclic-groups/cyclic-group.md) for the specified choice of $r$ (stated without proof in Poonen, Section 2, paragraph following Lemma 6).
- Prove that $rE(K)\subseteq E_0(K_{\mathfrak p})$ for every nonzero prime ideal $\mathfrak p$ of $\mathcal O_K$ (stated without proof in Poonen, Section 2, paragraph following Lemma 6).
- Prove that $\hat h(P_1)>0$ for a generator $P_1$ of $rE(K)$ (used without proof in Poonen, Section 2, proof of Lemma 8, citing Silverman, Chapter VIII, Section 9).
- Prove that for a generator $P_1$ of $rE(K)$, there is a constant $C$ independent of $m$ such that $|h(x(mP_1))-m^2\hat h(P_1)|\le C$ for all $m\in\mathbb Z\setminus\{0\}$ (used without proof in Poonen, Section 2, proof of Lemma 8, citing Silverman, Chapter VIII, Section 9).
- Prove that for a smooth projective geometrically integral curve $X/K$ of genus at least one, a place $v$ of $K$, a nonconstant rational function $\phi$ on $X$, and any sequence of distinct points $P_j\in X(K)$, the values $u_j=\phi(P_j)$ are finite and nonzero with $h(u_j)>0$ for all sufficiently large $j$ and satisfy $\lim_{j\to\infty}\log\|u_j\|_v/h(u_j)=0$ (used without proof in Poonen, Section 2, Proposition 7, citing Serre, Section 7.4).

## Sources

- Bjorn Poonen, *Using elliptic curves of rank one towards the undecidability of Hilbert's tenth problem over rings of algebraic integers*, Algorithmic Number Theory, ANTS-V, Lecture Notes in Computer Science 2369, Springer, 2002, pp. 33–42, https://doi.org/10.1007/3-540-45455-1_4. Version read: arXiv:math/0204001v1, Section 2, Lemma 8 and its proof.

# Coordinate ratios approximate squares modulo denominator ideals

Let $F\subseteq K$ be number fields with [rings of integers](../../algebraic-number-theory/number-fields-embeddings/ring-of-integers.md) $\mathcal O_F\subseteq\mathcal O_K$. Let $E$ be an [elliptic curve](../../../AlgebraicGeometry/algebraic-curves/elliptic-curve-weierstrass.md) over $F$ whose [Mordell–Weil ranks](../../arithmetic-geometry/mordell-weil-rank-of-an-elliptic-curve.md) over $F$ and $K$ are both one. Fix the model $y^2=x^3+ax+b$ with $a,b\in\mathcal O_F$; $O$ is its point at infinity and identity, and $x$ is its chosen coordinate function. For each nonzero prime ideal $\mathfrak p$ of $\mathcal O_K$, let $K_{\mathfrak p}$ and $\mathcal O_{\mathfrak p}$ be the completions of $K$ and $\mathcal O_K$. Let $E_0(K_{\mathfrak p})$ consist of points whose reduction is smooth on the reduced projective cubic. Choose a sufficiently large positive integer $r$ divisible by the order of the torsion subgroup of $E(K)$, the index $[E(K):E(F)]$, and each index $[E(K_{\mathfrak p}):E_0(K_{\mathfrak p})]$ at a prime where the reduced cubic is singular. Write $rE(K)$ for the image of multiplication by $r$ on $E(K)$.

For $u\in K^\times$, the denominator ideal is $\operatorname{den}(u)=\{b\in\mathcal O_K:bu\in\mathcal O_K\}$. Ideal divisibility $I\mid J$ means $J\subseteq I$; an element as a divisor denotes its principal ideal. For $u\in K^\times$, $\operatorname{num}(u)=\operatorname{den}(u^{-1})$, and $\operatorname{num}(0)=(0)$.

Suppose $P\in rE(K)\setminus\{O\}$ and $m\in\mathbb{Z}\setminus\{0\}$. Let $t=x(P)$ and $t'=x(mP)$. Then

$$
\operatorname{den}(t)\mid
\operatorname{num}\bigl((t/t'-m^2)^2\bigr).
$$

## Depends on

- [Power series w(z) of a Weierstrass curve](../../../AlgebraicGeometry/not-yet-classified/formal-group-law/formal-w.md)
- [Elliptic curve in Weierstrass form](../../../AlgebraicGeometry/algebraic-curves/elliptic-curve-weierstrass.md)
- [Integral closure of ℤ in a field and the ring of integers of a number field](../../algebraic-number-theory/number-fields-embeddings/ring-of-integers.md)
- [Mordell–Weil rank of an elliptic curve](../../arithmetic-geometry/mordell-weil-rank-of-an-elliptic-curve.md)

## Proof depends on

- [Formal group of a Weierstrass curve](../../../AlgebraicGeometry/not-yet-classified/formal-group/formal-group.md)

## Expansion

- Prove that for sufficiently large $r$, $\operatorname{den}(x(mP))\ne\operatorname{den}(x(P))$ for every $P\in rE(K)\setminus\{O\}$ and $m\in\mathbb Z\setminus\{-1,0,1\}$ (Poonen, Section 2, Lemma 8).
- Prove that for sufficiently large $r$, $\operatorname{den}(x(P))\ne(1)$ for every $P\in rE(K)\setminus\{O\}$ (Poonen, Section 2, Lemma 8).
- Prove that $rE(K)\subseteq E(F)$ for the specified choice of $r$ (Poonen, Section 2, paragraph following Lemma 6).
- Prove that $rE(K)$ is an infinite [cyclic group](../../../GroupTheory/group-basics/cyclic-groups/cyclic-group.md) for the specified choice of $r$ (Poonen, Section 2, paragraph following Lemma 6).
- Prove that $rE(K)\subseteq E_0(K_{\mathfrak p})$ for every nonzero prime ideal $\mathfrak p$ of $\mathcal O_K$ (Poonen, Section 2, paragraph following Lemma 6).
- Define $E_1(K_{\mathfrak p})$ as the kernel of reduction from $E_0(K_{\mathfrak p})$ to the smooth points of the reduced cubic (Poonen, Section 2, Lemma 6).
- Prove that for the integral Weierstrass model above, its [formal group](../../../AlgebraicGeometry/not-yet-classified/formal-group/formal-group.md) $\mathcal F$ with [parameter $z=-x/y$](../../../AlgebraicGeometry/not-yet-classified/formal-group-law/formal-w.md) gives an isomorphism $\mathcal F(\mathfrak p\mathcal O_{\mathfrak p})\simeq E_1(K_{\mathfrak p})$, sending $0$ to $O$ and a nonzero parameter to $(x(z),y(z))$ (used without proof in Poonen, Section 2, proof of Lemma 9, citing Silverman, Chapter IV).
- Prove that the coordinate Laurent series have coefficients in $\mathcal O_K$ and leading terms $x(z)=z^{-2}+\cdots$ and $y(z)=-z^{-3}+\cdots$ (used without proof in Poonen, Section 2, proof of Lemma 9, citing Silverman, Chapter IV).
- Define $v_{\mathfrak p}:K_{\mathfrak p}\to\mathbb Z\cup\{\infty\}$ by $v_{\mathfrak p}(0)=\infty$ and $v_{\mathfrak p}(u)=k$ when $u\in\mathfrak p^k\mathcal O_{\mathfrak p}\setminus\mathfrak p^{k+1}\mathcal O_{\mathfrak p}$ (Poonen, Section 2, proof of Lemma 11).
- Prove that for every nonzero prime ideal $\mathfrak p$ of $\mathcal O_K$, every $P\in rE(K)\cap E_1(K_{\mathfrak p})\setminus\{O\}$ with $n=v_{\mathfrak p}(z(P))>0$, and every $m\in\mathbb Z\setminus\{0\}$, one has $z(mP)-mz(P)\in\mathfrak p^{2n}\mathcal O_{\mathfrak p}$ (Poonen, Section 2, proof of Lemma 11).
- Prove that for every nonzero prime ideal $\mathfrak p$ of $\mathcal O_K$ and every $P\in rE(K)\cap E_1(K_{\mathfrak p})\setminus\{O\}$ with $n=v_{\mathfrak p}(z(P))>0$, the exponent of $\mathfrak p$ in $\operatorname{den}(x(P))$ is $2n$ (Poonen, Section 2, proof of Lemma 11).

## Sources

- Bjorn Poonen, *Using elliptic curves of rank one towards the undecidability of Hilbert's tenth problem over rings of algebraic integers*, Algorithmic Number Theory, ANTS-V, Lecture Notes in Computer Science 2369, Springer, 2002, pp. 33–42, https://doi.org/10.1007/3-540-45455-1_4. Version read: arXiv:math/0204001v1, Section 2, Lemma 11 and its proof.

# Every nonzero ideal divides a point denominator

Let $F\subseteq K$ be number fields and let $E$ be an [elliptic curve](../../../AlgebraicGeometry/algebraic-curves/elliptic-curve-weierstrass.md) defined over $F$ whose [Mordell–Weil ranks](../../arithmetic-geometry/mordell-weil-rank-of-an-elliptic-curve.md) over $F$ and $K$ are both one. Fix the model $y^2=x^3+ax+b$ with $a,b\in\mathcal O_F$; let $O$ be its point at infinity and $x$ its chosen coordinate function. For each nonzero prime ideal $\mathfrak p$ of $\mathcal O_K$, let $K_{\mathfrak p}$ and $\mathcal O_{\mathfrak p}$ be the completions of $K$ and $\mathcal O_K$. Let $E_0(K_{\mathfrak p})$ consist of points whose reduction is smooth on the reduced projective cubic. Choose a positive integer $r$ divisible by the order of the torsion subgroup of $E(K)$, the index $[E(K):E(F)]$, and each index $[E(K_{\mathfrak p}):E_0(K_{\mathfrak p})]$ at a prime where the reduced cubic is singular, and write $rE(K)$ for the image of multiplication by $r$ on $E(K)$. Suppose $r$ is large enough that the [distinct-denominators lemma](distinct-denominators.md) holds.

For $u\in K^\times$, the denominator ideal in the [ring of integers](../../algebraic-number-theory/number-fields-embeddings/ring-of-integers.md) $\mathcal O_K$ is $\operatorname{den}(u)=\{b\in\mathcal O_K:bu\in\mathcal O_K\}$. Ideal divisibility $I\mid J$ means $J\subseteq I$; an element as a divisor denotes its principal ideal.

If $I\subseteq\mathcal{O}_K$ is a nonzero ideal, then there exists $P\in rE(K)\setminus\{O\}$ such that

$$
I\mid\operatorname{den}(x(P)).
$$

## Depends on

- [Elliptic curve in Weierstrass form](../../../AlgebraicGeometry/algebraic-curves/elliptic-curve-weierstrass.md)
- [Integral closure of ℤ in a field and the ring of integers of a number field](../../algebraic-number-theory/number-fields-embeddings/ring-of-integers.md)
- [Denominators of nontrivial multiples are distinct](distinct-denominators.md)
- [Mordell–Weil rank of an elliptic curve](../../arithmetic-geometry/mordell-weil-rank-of-an-elliptic-curve.md)

## Proof depends on

- [Formal group of a Weierstrass curve](../../../AlgebraicGeometry/not-yet-classified/formal-group/formal-group.md)

## Expansion

- Prove that $rE(K)\subseteq E(F)$ for the specified choice of $r$ (Poonen, Section 2, paragraph following Lemma 6).
- Prove that $rE(K)$ is an infinite [cyclic group](../../../GroupTheory/group-basics/cyclic-groups/cyclic-group.md) for the specified choice of $r$ (Poonen, Section 2, paragraph following Lemma 6).
- Prove that $rE(K)\subseteq E_0(K_{\mathfrak p})$ for every nonzero prime ideal $\mathfrak p$ of $\mathcal O_K$ (Poonen, Section 2, paragraph following Lemma 6).
- Prove that for $P,P'\in rE(K)\setminus\{O\}$, $\operatorname{den}(x(P))\mid\operatorname{den}(x(P'))$ if and only if $P'=nP$ for some $n\in\mathbb Z\setminus\{0\}$ (Poonen, Section 2, Lemma 9).
- Define $E_1(K_{\mathfrak p})$ as the kernel of reduction from $E_0(K_{\mathfrak p})$ to the smooth points of the reduced cubic (Poonen, Section 2, Lemma 6).
- Define the local parameter $z=-x/y$ at $O$ (Poonen, Section 2, proof of Lemma 9).
- Prove that for the integral Weierstrass model above, its [formal group](../../../AlgebraicGeometry/not-yet-classified/formal-group/formal-group.md) $\mathcal F$ with parameter $z=-x/y$ gives an isomorphism $\mathcal F(\mathfrak p\mathcal O_{\mathfrak p})\simeq E_1(K_{\mathfrak p})$, sending $0$ to $O$ and a nonzero parameter to $(x(z),y(z))$ (used without proof in Poonen, Section 2, proof of Lemma 9, citing Silverman, Chapter IV).
- Prove that the coordinate Laurent series have coefficients in $\mathcal O_K$ and leading terms $x(z)=z^{-2}+\cdots$ and $y(z)=-z^{-3}+\cdots$ (used without proof in Poonen, Section 2, proof of Lemma 9, citing Silverman, Chapter IV).
- Define $G_I=\{O\}\cup\{Q\in rE(K)\setminus\{O\}:I\mid\operatorname{den}(x(Q))\}$ for a nonzero ideal $I\subseteq\mathcal O_K$ (Poonen, Section 2, proof of Lemma 9).
- Prove that for $n\ge1$, $G_{\mathfrak p^n}$ is the intersection of $rE(K)$ with the formal-group image of $\mathfrak p^{\lceil n/2\rceil}\mathcal O_{\mathfrak p}$ (Poonen, Section 2, proof of Lemma 9).
- Prove that for every integer $k\ge1$, the image of $\mathcal F(\mathfrak p^k\mathcal O_{\mathfrak p})$ is an open subgroup of $E(K_{\mathfrak p})$ (used without proof in Poonen, Section 2, proof of Lemma 10).
- Prove that $E(K_{\mathfrak p})$ is compact in its $\mathfrak p$-adic topology (used without proof in Poonen, Section 2, proof of Lemma 6).
- Prove that every open subgroup of a compact topological group has finite index (used without proof in Poonen, Section 2, proof of Lemma 6).
- Prove that if $H$ is a subgroup of finite index in $E(K_{\mathfrak p})$ and $Q$ generates the infinite cyclic subgroup $rE(K)$, then $nQ\in H\cap rE(K)$ for some nonzero integer $n$ (used without proof in Poonen, Section 2, proof of Lemma 10).

## Sources

- Bjorn Poonen, *Using elliptic curves of rank one towards the undecidability of Hilbert's tenth problem over rings of algebraic integers*, Algorithmic Number Theory, ANTS-V, Lecture Notes in Computer Science 2369, Springer, 2002, pp. 33–42, https://doi.org/10.1007/3-540-45455-1_4. Version read: arXiv:math/0204001v1, Section 2, Lemma 10 and its proof.

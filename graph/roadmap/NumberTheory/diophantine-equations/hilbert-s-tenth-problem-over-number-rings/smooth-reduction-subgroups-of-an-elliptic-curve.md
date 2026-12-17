# Smooth reduction and finite-index subgroups of local elliptic-curve points

Let $F\subseteq K$ be number fields with [rings of integers](../../algebraic-number-theory/number-fields-embeddings/ring-of-integers.md) $\mathcal{O}_F\subseteq\mathcal{O}_K$. Let $E$ be an [elliptic curve](../../../AlgebraicGeometry/algebraic-curves/elliptic-curve-weierstrass.md) over $F$ whose [Mordell–Weil ranks](../../arithmetic-geometry/mordell-weil-rank-of-an-elliptic-curve.md) satisfy $\operatorname{rk}E(F)=\operatorname{rk}E(K)=1$. Use a Weierstrass model $y^2=x^3+ax+b$, with $a,b\in\mathcal{O}_F$. Let $O$ denote the point at infinity, the identity of $E(F)$. For each nonarchimedean place $\mathfrak p$ of $K$, let $K_{\mathfrak p}$ denote the completion of $K$ at $\mathfrak p$, and let $\mathbb{F}_{\mathfrak p}$ denote the residue field. Reducing coefficients modulo $\mathfrak p$ yields the possibly singular curve

$$
E_{\mathfrak p}
=
\operatorname{Proj}
\left(
\mathbb{F}_{\mathfrak p}[X,Y,Z]
/
(Y^2Z-X^3-\bar aXZ^2-\bar bZ^3)
\right)
$$

over $\mathbb{F}_{\mathfrak p}$. Let $E_{\mathfrak p}^{\mathrm{smooth}}$ denote its smooth part. Let $E_0(K_{\mathfrak p})$ be the set of points of $E(K_{\mathfrak p})$ whose reduction modulo $\mathfrak p$ lies in $E_{\mathfrak p}^{\mathrm{smooth}}(\mathbb{F}_{\mathfrak p})$.

For every nonarchimedean place $\mathfrak p$:

1. $E_0(K_{\mathfrak p})$ is a subgroup of $E(K_{\mathfrak p})$.
2. $E_{\mathfrak p}^{\mathrm{smooth}}(\mathbb{F}_{\mathfrak p})$ is an abelian group under the usual chord-tangent law.
3. Reduction modulo $\mathfrak p$ gives a surjective group homomorphism $\operatorname{red}_{\mathfrak p}\colon E_0(K_{\mathfrak p})\to E_{\mathfrak p}^{\mathrm{smooth}}(\mathbb{F}_{\mathfrak p})$.
4. Both $E_0(K_{\mathfrak p})$ and $E_1(K_{\mathfrak p}):=\ker(\operatorname{red}_{\mathfrak p})$ are of finite index in $E(K_{\mathfrak p})$.

## Depends on

- [Integral closure of ℤ in a field and the ring of integers of a number field](../../algebraic-number-theory/number-fields-embeddings/ring-of-integers.md)
- [Mordell–Weil rank of an elliptic curve](../../arithmetic-geometry/mordell-weil-rank-of-an-elliptic-curve.md)
- [Elliptic curve in Weierstrass form](../../../AlgebraicGeometry/algebraic-curves/elliptic-curve-weierstrass.md)

## Proof depends on

None.

## Expansion

- Define the completion $K_{\mathfrak p}$ of $K$ at a nonarchimedean place $\mathfrak p$ (Poonen, Section 2.3, notation preceding the four-part lemma about $E_0(K_{\mathfrak p})$).
- Define the residue field $\mathbb{F}_{\mathfrak p}$ (Poonen, Section 2.3, notation preceding the four-part lemma about $E_0(K_{\mathfrak p})$).
- Define the smooth part $E_{\mathfrak p}^{\mathrm{smooth}}$ of the reduced curve (Poonen, Section 2.3, definitions preceding the four-part lemma about $E_0(K_{\mathfrak p})$).
- Prove that $E_0(K_{\mathfrak p})$ is open in $E(K_{\mathfrak p})$ in the $\mathfrak p$-adic topology (used without proof in Poonen, Section 2.3, proof of assertion 4).
- Prove that $E_1(K_{\mathfrak p})$ is open in $E(K_{\mathfrak p})$ in the $\mathfrak p$-adic topology (used without proof in Poonen, Section 2.3, proof of assertion 4).
- Prove that $E(K_{\mathfrak p})$ is compact in the $\mathfrak p$-adic topology (used without proof in Poonen, Section 2.3, proof of assertion 4).
- Prove that every open subgroup of a compact topological group has finite index (used without proof in Poonen, Section 2.3, proof of Lemma 6).

## Sources

- Bjorn Poonen, *Using elliptic curves of rank one towards the undecidability of Hilbert's tenth problem over rings of algebraic integers*, in *Algorithmic Number Theory* (ANTS-V), Lecture Notes in Computer Science 2369, Springer, 2002, pp. 33–42, https://doi.org/10.1007/3-540-45455-1_4. Section 2.3, Lemma 6 and the definitions preceding it; also arXiv:math/0204001v1, the same subsection.
- Joseph H. Silverman, *The Arithmetic of Elliptic Curves*, Springer-Verlag, New York, 1992 (corrected reprint of the 1986 original). Proposition VII.2.1.

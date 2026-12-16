# Canonical Néron–Tate height and bilinear height pairing on an elliptic curve

On an elliptic curve $E$ over a number field $K$, the canonical Néron–Tate height is the Tate limit $\hat{h}_E(P) = \frac{1}{2} \lim_{n \to \infty} 4^{-n} h_x(2^n P)$, and its polarization defines the symmetric bilinear Néron–Tate height pairing.

Let $K$ be a number field and let $E$ be an elliptic curve over $K$ given by a Weierstrass equation with $x$-coordinate morphism $x \colon E \to \mathbb{P}^1$. Let $h_x \colon E(\bar{K}) \to \mathbb{R}_{\ge 0}$ be $h_x(P) = h(x(P))$ for $P \ne O$, where $h$ is the absolute logarithmic height on $\mathbb{P}^1(\bar{K})$ (Silverman, §§VIII.5–6), and $h_x(O) = 0$. For $P \in E(F)$ with $F$ a number field, Mathlib's `WeierstrassCurve.Affine.Point.naiveHeight` is $[F : \mathbb{Q}] \cdot h_x(P)$. The **canonical (Néron–Tate) height** on $E(\bar{K})$ is defined by

$$
\hat{h}_E(P) = \frac{1}{2} \lim_{n \to \infty} 4^{-n} h_x(2^n P).
$$

It is the unique real-valued function on $E(\bar{K})$ satisfying $\hat{h}_E(P) = \frac{1}{2} h_x(P) + O(1)$ and $\hat{h}_E(2P) = 4 \hat{h}_E(P)$ for all $P \in E(\bar{K})$. It is nonnegative, independent of the choice of Weierstrass coordinate $x$, satisfies the exact parallelogram law

$$
\hat{h}_E(P + Q) + \hat{h}_E(P - Q) = 2\hat{h}_E(P) + 2\hat{h}_E(Q),
$$

and obeys $\hat{h}_E(mP) = m^2 \hat{h}_E(P)$ for every $m \in \mathbb{Z}$.

The **Néron–Tate height pairing** on $E(\bar{K}) \times E(\bar{K})$ is the symmetric biadditive pairing

$$
\langle P, Q \rangle_E = \hat{h}_E(P + Q) - \hat{h}_E(P) - \hat{h}_E(Q),
$$

which satisfies $\langle P, P \rangle_E = 2\hat{h}_E(P)$ and vanishes whenever either argument is a torsion point.

Convention: under this normalization (Silverman, §VIII.9), $\hat{h}_E$ is half the unhalved $x$-coordinate canonical height $\lim_{n \to \infty} 4^{-n} h_x(2^n P)$, so the diagonal entry $\langle P, P \rangle_E = 2\hat{h}_E(P)$ equals the unhalved absolute canonical height.

## Depends on

- [The Néron–Tate height of an abelian variety over a number field](../../../../AlgebraicGeometry/abelian-varieties/heights-and-isogeny-estimates/n-ron-tate-heights/neron-tate-height.md), for the general canonical height on abelian varieties

## Proof depends on

- [The Néron–Tate height of an abelian variety over a number field](../../../../AlgebraicGeometry/abelian-varieties/heights-and-isogeny-estimates/n-ron-tate-heights/neron-tate-height.md), for existence, nonnegativity, quadratic scaling, and the parallelogram law
- [Height unique](../../../../AlgebraicGeometry/abelian-varieties/heights-and-isogeny-estimates/n-ron-tate-heights/height-unique.md), for uniqueness of the canonical height characterized by bounded difference from the naive height and quadraticity

## Sources

- Joseph H. Silverman, [*The Arithmetic of Elliptic Curves*](https://doi.org/10.1007/978-0-387-09494-6), 2nd ed., GTM 106, Springer, 2009, Chapter VIII, §9, Proposition VIII.9.1 (p. 247), the definition of $\hat{h}$ (p. 248), Theorem VIII.9.3 (pp. 248–251) and the pairing (p. 252).

# Tangent-plane side of the focal points on an elliptic parallel

**Lemma (specializing Paulin, §8.4.2, pp. 332–333).** Let $I$ be an open interval and let $s\mapsto(r(s),h(s))$ be a smooth embedded unit-speed meridian on $I$, with radius $r>0$ and height $h$. Write $k$ for its signed curvature in the plane with the standard orientation given by the ordered axes $(r,h)$. Let $M\subset\mathbb{R}^3$ be the embedded surface of revolution parametrized by $X(s,\phi)=(r(s)\cos\phi,r(s)\sin\phi,h(s))$, with $\phi$ taken modulo $2\pi$. Choose the unit normal $N$ given by $N(X(s,\phi))=(X_s\times X_\phi)/r(s)$, where the subscripts denote partial derivatives.

Suppose $r''(s_0)<0$ for some $s_0\in I$. At each point $p=X(s_0,\phi_0)$ of that parallel, the principal curvatures for $-dN$, in meridian and parallel order, are $\lambda_1=k(s_0)$ and $\lambda_2=h'(s_0)/r(s_0)$, and both are nonzero. The two principal focal points, defined by $p+\lambda_i^{-1}N(p)$ for $i=1,2$, lie in the same open half-space bounded by the tangent plane $T_pM$ through $p$ as all sufficiently nearby points of $M$ other than $p$. The two focal points need not be distinct.

**Proof.** The profile identity $r''=-kh'$ gives $k(s_0)h'(s_0)>0$. Since $r(s_0)>0$, the two principal curvatures have the same nonzero sign $\epsilon$. In particular the Gaussian curvature is $K(p)=\lambda_1\lambda_2=-r''(s_0)/r(s_0)>0$.

Use a local angular coordinate near $\phi_0$ and measure signed height above the tangent plane by $F(s,\phi)=(X(s,\phi)-p)\cdot N(p)$. At $(s_0,\phi_0)$, the height is zero and its first derivatives vanish because $X_s$ and $X_\phi$ are tangent. Its second derivatives are the normal components of the second derivatives of $X$, so its Hessian there is the scalar second fundamental form in the coordinate basis, $\operatorname{diag}(k(s_0),r(s_0)h'(s_0))$. Both diagonal entries have sign $\epsilon$. The definite quadratic term therefore dominates the second-order Taylor remainder, giving height of sign $\epsilon$ at all sufficiently close parameter pairs other than $(s_0,\phi_0)$. Since the parametrization is an embedding, these pairs cover a punctured neighborhood of $p$ in $M$.

The signed height of each focal point is $\lambda_i^{-1}$, also of sign $\epsilon$. The points coincide exactly when $\lambda_1=\lambda_2$, as on the unit sphere away from its poles: its profile $r(s)=\cos s$, $h(s)=\sin s$ on $(-\pi/2,\pi/2)$ has $k=h'/r=1$.

## Depends on

- [Bending along the two coordinate curves](principal-bends.md)

## Sources

- Frédéric Paulin, [*Introduction topologique à la géométrie*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf), M1, 2025–26, §8.4.1, pp. 328–329 (rotational parametrization and unit-sphere profile); §8.4.2, p. 330, (54) (normal components of second derivatives), p. 331, (59) (unit normal), p. 332, immediately before (60), (60)–(61), and the focal-point formulas following (61) (profile identity, second form, principal curvatures, and focal offsets), and p. 333 (elliptic-point tangent-plane and focal-point conclusions).

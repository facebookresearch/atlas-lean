# Two rank-one quadratic twists over a finite extension of the complex rational function field in two variables

Let $\mathbb{C}(t_1,t_2)$ be the rational function field in two variables over the complex numbers, and let $K$ be a finite extension of $\mathbb{C}(t_1,t_2)$, including $K = \mathbb{C}(t_1,t_2)$. Let $E: y^2 = x^3 + ax + b$ be an elliptic curve with $a,b \in \mathbb{C}$, $b \neq 0$, and no complex multiplication.

There exist $z_1,z_2 \in K$ such that $\mathbb{C}(z_1,z_2)$ has transcendence degree $2$ over $\mathbb{C}$ and the two elliptic curves $\mathcal{E}_1: (z_1^3 + a z_1 + b) y^2 = x^3 + ax + b$ and $\mathcal{E}_2: (z_2^3 + a z_2 + b) y^2 = x^3 + ax + b$ have rank one over $K$ with generators $(z_1,1)$ and $(z_2,1)$ respectively (modulo $2$-torsion).

## Depends on

- [Elliptic curve in Weierstrass form over a field of characteristic not 2 or 3: the projective curve y^2 = x^3 + ax + b with 4a^3 + 27b^2 ≠ 0, with its point at infinity](../../../AlgebraicGeometry/algebraic-curves/elliptic-curve-weierstrass.md)
- [Mordell–Weil rank of an elliptic curve](../../arithmetic-geometry/mordell-weil-rank-of-an-elliptic-curve.md)

## Proof depends on

None.

## Expansion

- Prove that given a smooth projective geometrically connected curve $C$ over a field $k$ of characteristic zero, an elliptic curve $E: y^2 = x^3 + ax + b$ over $k$ with $b \neq 0$, and a finite nonempty set $Q$ of closed points of $C$, there exists a non-constant $k$-morphism $g$ admissible for $E$ and $Q$ (used without proof in Eisentraeger, Section 3, citing Moret-Bailly).
- Prove that if $g$ is admissible for $E$, then $\lambda g$ is still admissible for all but finitely many $\lambda \in k^{*}$ (Section 3).
- Prove that for $f$ admissible for $E$ and $Q$, the natural homomorphism $\mathcal{E}(k(T)) \hookrightarrow \mathcal{E}_{\lambda f}(F)$ induced by $k(T) \hookrightarrow F$ sending $T$ to $\lambda f$ is an isomorphism for infinitely many $\lambda \in \mathbb{Z}$, where $\mathcal{E}_{\lambda f}: ((\lambda f)^3 + a(\lambda f) + b) y^2 = x^3 + ax + b$ (used without proof in Eisentraeger, Theorem 3.1, citing Moret-Bailly).
- Prove that if $E$ has no complex multiplication, then the twist $(T^3 + aT + b) y^2 = x^3 + ax + b$ has rank one over $k(T)$ with generator $(T,1)$ modulo $2$-torsion (used without proof in Eisentraeger, Section 3, citing Denef).
- Prove that for $k$ the algebraic closure of $\mathbb{C}(t_2)$ in $K$, there exists a smooth, projective, geometrically connected curve $C$ over $k$ with function field $K$ (Theorem 3.2).

## Sources

- Kirsten Eisenträger (Eisentraeger), *Hilbert's tenth problem for function fields of varieties over $\mathbb{C}$*, Int. Math. Res. Not. 2004, no. 59, 3191–3205, https://doi.org/10.1155/S1073792804141354, read in the copy arXiv:math/0609540v1 (numbering of that version): Theorem 3.2.

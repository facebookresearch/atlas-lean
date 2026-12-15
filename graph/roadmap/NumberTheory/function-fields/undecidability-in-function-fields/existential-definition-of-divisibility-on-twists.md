# Existential definition of the divisibility relation on rank-one twists away from finitely many exceptions

Let $K$ be a finite extension of $\mathbb{C}(t_1,t_2)$. Let $E: y^2 = x^3 + ax + b$ be an elliptic curve with $a,b \in \mathbb{C}$, $b \neq 0$, no complex multiplication, and such that $(0,\sqrt{b})$ has infinite order. Let $z_1,z_2 \in K$ be such that $\mathbb{C}(z_1,z_2)$ has transcendence degree $2$ over $\mathbb{C}$ and the twists $\mathcal{E}_1: (z_1^3 + a z_1 + b) y^2 = x^3 + ax + b$ and $\mathcal{E}_2: (z_2^3 + a z_2 + b) y^2 = x^3 + ax + b$ have rank one over $K$ with generators $(z_1,1)$ and $(z_2,1)$ respectively (modulo $2$-torsion). Let $L = K(h_1,h_2)$ where $h_i^2 = z_i^3 + a z_i + b$ for $i = 1,2$. Let $P_1 = (z_1,h_1)$ and $P_2 = (z_2,h_2)$ on $E$. For a point $P$ on $E$, let $x(P)$ and $y(P)$ denote its $x$- and $y$-coordinates. Let $\alpha = [L:\mathbb{C}(z_1,z_2,h_1,h_2)]$. Let $\mid$ satisfy $(n,1) \mid (m,s)$ if and only if $m = ns$ for all $n,m,s \in \mathbb{Z}$.

Then there exists a finite set $U \subseteq \mathbb{Z}$, possibly empty, such that for all $m \in \mathbb{Z} \setminus U$ and all $n,r \in \mathbb{Z}$, $(m,1) \mid (n,r)$ holds if and only if there exist $y_0,z_0,\dots,y_{\alpha},z_{\alpha} \in L^{*} = L \setminus \{0\}$ with $x(nP_1 + rP_2) y_0^2 + x(mP_1 + P_2) z_0^2 = 1$, $x(2nP_1 + 2rP_2) y_1^2 + x(mP_1 + P_2) z_1^2 = 1$, and $x(2^{i}nP_1 + 2^{i}rP_2) y_i^2 + x(mP_1 + P_2) z_i^2 = 1$ for $i = 2,\dots,\alpha$.

## Depends on

- [Elliptic curve in Weierstrass form over a field of characteristic not 2 or 3: the projective curve y^2 = x^3 + ax + b with 4a^3 + 27b^2 ≠ 0, with its point at infinity](../../../AlgebraicGeometry/algebraic-curves/elliptic-curve-weierstrass.md)
- [Mordell–Weil rank of an elliptic curve](../../arithmetic-geometry/mordell-weil-rank-of-an-elliptic-curve.md)
- [Two rank-one quadratic twists over a finite extension of the complex rational function field in two variables](rank-one-quadratic-twists-over-function-fields.md)

## Proof depends on

None.

## Expansion

- Prove that when $n = mr$, the quadratic form $x(nP_1 + rP_2) y^2 + x(mP_1 + P_2) z^2 - w^2$ has a nontrivial zero over $\mathbb{C}(x(mP_1 + P_2), y(mP_1 + P_2))$ (used without proof in Eisentraeger, Theorem 4.1, citing Tsen-Lang).
- Prove that the quadratic form $x(nP_1 + rP_2) y^2 + x(mP_1 + P_2) z^2 - w^2$ has a nontrivial zero $(y,z,w)$ with $y \cdot z \cdot w \neq 0$ (Theorem 4.1).
- Prove that for $F = \mathbb{C}(z_1,z_2,h_1,h_2)$, $P_2' = mP_1 + P_2$, and $v_m$ a discrete valuation of $F$ extending the valuation $v$ with $v(z_2') = 1$, only finitely many $v_m$ ramify in $L$ (Theorem 4.1).

## Sources

- Kirsten Eisenträger (Eisentraeger), *Hilbert's tenth problem for function fields of varieties over $\mathbb{C}$*, Int. Math. Res. Not. 2004, no. 59, 3191–3205, https://doi.org/10.1155/S1073792804141354, read in the copy arXiv:math/0609540v1 (numbering of that version): Theorem 4.1.

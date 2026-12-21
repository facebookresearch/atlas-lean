# Everywhere local solubility of Selmer's cubic

Selmer's cubic $C \colon 3x^3 + 4y^3 + 5z^3 = 0$ has smooth rational points in $\mathbb{R}$ and in $\mathbb{Q}_p$ for every prime $p$, so $C(\mathbb{A}_{\mathbb{Q}}) \ne \emptyset$.

**Theorem (Everywhere local solubility of $3x^3 + 4y^3 + 5z^3 = 0$).** For the smooth plane cubic $C \colon F(x, y, z) = 3x^3 + 4y^3 + 5z^3 = 0$, the set of local points $C(\mathbb{Q}_v)$ is nonempty for every place $v$ of $\mathbb{Q}$:

1. **Real place $v = \infty$:** $(1 : 1 : -(7/5)^{1/3}) \in C(\mathbb{R})$.
2. **Prime $p = 2$:** $(x_0, y_0, z_0) = (1, 0, 1)$ satisfies $F(1, 0, 1) = 8$ ($v_2(8) = 3$) and $\partial_z F(1, 0, 1) = 15$ ($v_2(15) = 0$), so $v_2(F) = 3 > 0 = 2\,v_2(\partial_z F)$, which lifts uniquely by Hensel's lemma to a point $(1 : 0 : z) \in C(\mathbb{Q}_2)$ with $z \in \mathbb{Z}_2$, $z \equiv 1 \pmod{8}$.
3. **Prime $p = 3$:** $(x_0, y_0, z_0) = (0, 1, 4)$ satisfies $F(0, 1, 4) = 4 + 320 = 324 = 4 \cdot 3^4$ ($v_3(324) = 4$) and $\partial_y F(0, 1, 4) = 12$ ($v_3(12) = 1$), so $v_3(F) = 4 > 2 = 2\,v_3(\partial_y F)$, which lifts uniquely by Hensel's lemma to a point $(0 : y : 4) \in C(\mathbb{Q}_3)$ with $y \in \mathbb{Z}_3$, $y \equiv 1 \pmod{27}$.
4. **Prime $p = 5$:** $(x_0, y_0, z_0) = (1, 2, 0)$ satisfies $F(1, 2, 0) = 3 + 32 = 35$ ($v_5(35) = 1$) and $\partial_y F(1, 2, 0) = 48$ ($v_5(48) = 0$), so $v_5(F) = 1 > 0 = 2\,v_5(\partial_y F)$, which lifts uniquely by Hensel's lemma to a point $(1 : y : 0) \in C(\mathbb{Q}_5)$ with $y \in \mathbb{Z}_5$, $y \equiv 2 \pmod{5}$.
5. **All primes $p \ge 7$:** $C_{\mathbb{F}_p}$ is a smooth projective curve of genus $1$ over $\mathbb{F}_p$. By Lang's theorem on torsors under connected algebraic groups over finite fields (alternatively, the Hasse–Weil bound $|C(\mathbb{F}_p)| \ge p + 1 - 2\sqrt{p} = (\sqrt{p} - 1)^2 > 0$ for smooth genus-$1$ curves over $\mathbb{F}_p$ yields a point directly), $C(\mathbb{F}_p) \ne \emptyset$, and every smooth point of $C(\mathbb{F}_p)$ lifts to $C(\mathbb{Q}_p)$ by Hensel's lemma.

Consequently, $C(\mathbb{A}_{\mathbb{Q}}) = \prod_v C(\mathbb{Q}_v) \ne \emptyset$.

## Depends on

- [Smoothness and Jacobian of Selmer's cubic](selmer-cubic-smoothness-and-genus-one.md)
- [Hasse bound from Manin degree data](../../../../AlgebraicGeometry/elliptic-curves/elliptic-curves-over-finite-fields/hasse-bound/hasse-bound-2.md)

## Proof depends on

- [Smoothness and Jacobian of Selmer's cubic](selmer-cubic-smoothness-and-genus-one.md)
- [Hasse bound from Manin degree data](../../../../AlgebraicGeometry/elliptic-curves/elliptic-curves-over-finite-fields/hasse-bound/hasse-bound-2.md)

## Sources

- Ernst S. Selmer, *The Diophantine equation $ax^3 + by^3 + cz^3 = 0$*, Acta Mathematica 85 (1951), 203–362, §9, <https://doi.org/10.1007/BF02395746>.
- J. W. S. Cassels, *Lectures on Elliptic Curves*, London Mathematical Society Student Texts 24, Cambridge University Press, 1991, Chapter 18, <https://doi.org/10.1017/CBO9781139172530>.
- Barry Mazur, *On the passage from local to global in number theory*, Bulletin of the American Mathematical Society 29 (1993), no. 1, 14–50, Theorem 1 with its Commentary, and §9, <https://doi.org/10.1090/S0273-0979-1993-00414-2>.

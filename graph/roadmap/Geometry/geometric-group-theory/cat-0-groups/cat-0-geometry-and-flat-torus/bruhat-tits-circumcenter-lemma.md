# Bruhat–Tits circumcenter lemma

Every nonempty bounded subset $B$ of a complete $\mathrm{CAT}(0)$ metric space $(X, d)$ is contained in a unique closed ball of minimum radius $r_B = \inf_{x \in X} \sup_{b \in B} d(x, b)$, whose center $c(B) \in X$ is the circumcenter of $B$.

**Lemma (Bruhat–Tits Circumcenter Lemma).** Let $(X, d)$ be a **complete** $\mathrm{CAT}(0)$ metric space, and let $B \subseteq X$ be a nonempty bounded subset. Define the **circumradius** of $B$ by

$$
r_B = \inf_{x \in X} \sup_{b \in B} d(x, b) < \infty.
$$

Then there exists a **unique** point $c(B) \in X$ (the **circumcenter** of $B$) such that $B \subseteq \overline{B}(c(B), r_B)$. Moreover, for every isometry $g \in \operatorname{Isom}(X)$, $c(g(B)) = g(c(B))$.

**Proof.** Let $f(x) = \sup_{b \in B} d(x, b)$; by the triangle inequality, $f$ is $1$-Lipschitz and hence continuous on $X$. Take a minimizing sequence $(x_n)$ in $X$ with $f(x_n) \to r_B$. For any $m, n \ge 1$, let $m_{mn}$ be the midpoint of the unique geodesic segment $[x_m, x_n]$. For every $b \in B$, the $\mathrm{CN}$ inequality gives

$$
d(b, m_{mn})^2 \le \frac{1}{2} d(b, x_m)^2 + \frac{1}{2} d(b, x_n)^2 - \frac{1}{4} d(x_m, x_n)^2.
$$

Taking the supremum over $b \in B$ and noting $f(m_{mn}) \ge r_B$ yields

$$
\frac{1}{4} d(x_m, x_n)^2 \le \frac{1}{2} f(x_m)^2 + \frac{1}{2} f(x_n)^2 - r_B^2 \longrightarrow 0
$$

as $m, n \to \infty$. Thus $(x_n)$ is Cauchy, and by completeness of $X$ converges to a point $c \in X$. Continuity of $f$ gives $f(c) = \lim_{n \to \infty} f(x_n) = r_B$, so $B \subseteq \overline{B}(c, r_B)$. If $c'$ also satisfies $f(c') = r_B$, the same $\mathrm{CN}$ inequality gives $\tfrac{1}{4} d(c, c')^2 \le 0$, so $c' = c$. Equivariance $c(g(B)) = g(c(B))$ follows immediately from uniqueness because isometries preserve $r_B$ and closed balls.

## Depends on

- [CAT(0) space](../../../metric-geometry/nonpositive-curvature/cat-0-spaces/is-catzero.md)
- [Metric convexity, uniqueness of geodesics, and CN inequality in CAT(0) spaces](cat-0-comparison-and-metric-convexity.md)

## Proof depends on

- [Metric convexity, uniqueness of geodesics, and CN inequality in CAT(0) spaces](cat-0-comparison-and-metric-convexity.md)
- [CAT(0) space](../../../metric-geometry/nonpositive-curvature/cat-0-spaces/is-catzero.md)

## Sources

- Martin R. Bridson and André Haefliger, *Metric Spaces of Non-Positive Curvature*, Grundlehren der mathematischen Wissenschaften 319, Springer, 1999, [DOI 10.1007/978-3-662-12494-9](https://doi.org/10.1007/978-3-662-12494-9), Chapter II.2, Proposition II.2.7.
- F. Bruhat and J. Tits, *Groupes réductifs sur un corps local*, Publications Mathématiques de l'IHÉS 41 (1972), 5–251, [DOI 10.1007/BF02715544](https://doi.org/10.1007/BF02715544), Section 3.2.

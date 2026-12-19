# Harmonicity of the two Busemann functions of a line

**Lemma (Cheeger–Gromoll, proof of Theorem 2, p. 120, equations (1)–(3) and the harmonic replacement argument).** Let $(M,g)$ be a complete connected Riemannian manifold, let $\gamma:\mathbb{R}\to M$ be a geodesic line parametrized by arc length, and write $d_g$ for the Riemannian distance. Define the Busemann functions of its forward and backward rays by

$$
b_\pm(x)=\lim_{t\to\infty}\bigl(d_g(x,\gamma(\pm t))-t\bigr).
$$

Assume both $b_+$ and $b_-$ are superharmonic in the harmonic-comparison sense: for every compact region $D$ with smooth boundary and connected interior, let $h_\pm\in C(D)$ be harmonic on $\operatorname{int}D$ with $h_\pm|_{\partial D}=b_\pm|_{\partial D}$. The assumption is that $b_\pm\ge h_\pm$ on $D$. Then both Busemann functions are harmonic on $M$.

**Proof.** For $s,t>0$, the triangle inequality and the line property give $d_g(x,\gamma(t))+d_g(x,\gamma(-s))\ge t+s$. Equality holds for $x$ on the segment from $\gamma(-s)$ to $\gamma(t)$. Taking the limits gives $b_++b_-\ge0$ everywhere and $b_++b_-=0$ along $\gamma$.

Fix a point $y$ of the line and take such a region $D$ with $y\in\operatorname{int}D$. The harmonic function $h_++h_-$ has nonnegative boundary values, so the minimum principle gives $h_+(y)+h_-(y)\ge0$. Since $b_+(y)+b_-(y)=0$ and each $b_\pm(y)-h_\pm(y)$ is nonnegative, both differences vanish at $y$.

To propagate this contact, fix either sign and write $w=b_\pm-h_\pm$. If $w(q)=0$ at an interior point $q$, take any sufficiently small geodesic ball $B$ centered at $q$ with smooth boundary and $\overline B\subset\operatorname{int}D$. Let $v$ be the continuous harmonic replacement of $w$ on $\overline B$, with boundary values $w|_{\partial B}$. The function $v+h_\pm$ is the harmonic replacement of $b_\pm$ there, so comparison gives $w\ge v$. The boundary values of $v$ are nonnegative, hence $0\le v(q)\le w(q)=0$. By the strong minimum principle $v$ vanishes on $B$, and by continuity it vanishes on $\partial B$. Thus $w=0$ on the boundary of every sufficiently small ball centered at $q$, which makes $w$ zero in a neighborhood of $q$. The zero set is therefore open as well as closed in $\operatorname{int}D$. It contains $y$, so connectedness gives $b_\pm=h_\pm$ throughout $D$.

Any point of $M$ can be put in the interior of such a $D$ together with $y$ by enclosing a path between them in a relatively compact smoothly bounded connected region. Hence both Busemann functions are harmonic everywhere.

## Depends on

- [Geodesic rays, lines, and Busemann functions](busemann-function-and-lines.md)

## Sources

- J. Cheeger and D. Gromoll, [*The splitting theorem for manifolds of nonnegative Ricci curvature*](https://doi.org/10.4310/jdg/1214430220), J. Differential Geom. 6 (1971), 119–128, p. 119, harmonic-comparison definition and interior contact property following Theorem 1; proof of Theorem 2, p. 120, equations (1)–(3) and the following harmonic replacement argument.

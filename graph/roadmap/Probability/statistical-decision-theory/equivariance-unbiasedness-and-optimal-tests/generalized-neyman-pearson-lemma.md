# Generalized Neyman–Pearson lemma

Maximizing the integral of a test against one function subject to equality constraints on its integrals against others is solved, for interior feasible moments, by thresholding a linear combination of the functions, generalizing the Neyman–Pearson lemma.

**Theorem (generalized Neyman–Pearson lemma).** Let $f_1, \dots, f_{m+1}$ be real-valued $\mu$-integrable functions on a measure space $(\mathcal{X}, \mathcal{A}, \mu)$, and let $\mathcal{C}$ be the set of critical functions $\phi : \mathcal{X} \to [0, 1]$ satisfying

$$
\int \phi f_i\, d\mu = c_i, \qquad i = 1, \dots, m .
$$

(i) If $\phi^\ast \in \mathcal{C}$ satisfies, for some constants $k_1, \dots, k_m$, $\phi^\ast(x) = 1$ when $f_{m+1}(x) > \sum_i k_i f_i(x)$ and $\phi^\ast(x) = 0$ when $f_{m+1}(x) < \sum_i k_i f_i(x)$, then $\phi^\ast$ maximizes $\int \phi f_{m+1}\, d\mu$ over $\mathcal{C}$; if in addition $k_i \ge 0$ for all $i$, it also maximizes over critical functions with $\int \phi f_i\, d\mu \le c_i$. (ii) If $(c_1, \dots, c_m)$ is an interior point of the set $\{(\int \phi f_1, \dots, \int \phi f_m) : \phi \text{ critical}\}$, then such constants and a maximizing $\phi^\ast$ of this form exist, and every maximizer has this form $\mu$-almost everywhere.

## Expansion

Part (i) is the pointwise inequality $(\phi^\ast - \phi)(f_{m+1} - \sum k_i f_i) \ge 0$ integrated. For part (ii), set $w=\sum_{i=1}^{m+1}|f_i|$ and use the finite measure $d\nu=w\,d\mu$. Replace each $f_i$ by $f_i/w$ where $w>0$ and by zero elsewhere, preserving all the integrals. The set of critical functions is weak-star compact in $L^\infty(\nu)$, so the map $\phi \mapsto (\int \phi f_1, \dots, \int \phi f_{m+1})$ has a compact convex image $M$; the point $(c, c_{m+1}^\ast)$ with maximal last coordinate is a boundary point of $M$, and a supporting hyperplane through it, whose last coefficient is nonzero because $c$ is interior to the projection, gives the multipliers $k_i$.

## Depends on

- [Neyman–Pearson lemma](../../hypothesis-testing/neyman-pearson-dominated-two-simple.md)

## Proof depends on

- [Neyman–Pearson lemma](../../hypothesis-testing/neyman-pearson-dominated-two-simple.md)

## Sources

- G. B. Dantzig and A. Wald, "On the fundamental lemma of Neyman and Pearson", *The Annals of Mathematical Statistics*, 1951, Theorems 1 and 2, <https://doi.org/10.1214/aoms/1177729695>.
- E. L. Lehmann and J. P. Romano, "Testing Statistical Hypotheses", *Springer*, 2005, Theorem 3.6.1, <https://doi.org/10.1007/0-387-27605-X>.

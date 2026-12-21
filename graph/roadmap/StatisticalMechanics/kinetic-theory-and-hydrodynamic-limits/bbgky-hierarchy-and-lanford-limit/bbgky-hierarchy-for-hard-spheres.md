# BBGKY hierarchy for hard-sphere marginals

Integrating the $N$-particle hard-sphere Liouville equation over $N - s$ particles couples each $s$-particle marginal $f_N^{(s)}$ to $f_N^{(s+1)}$ through a boundary collision operator scaled by $(N - s)\varepsilon^{d-1}$.

Let $d \ge 2$, $N \ge 2$, $\varepsilon > 0$, and let $f_N(t, Z_N)$ be a symmetric continuous (or mild/Duhamel) solution of the $N$-particle hard-sphere Liouville equation on $\mathcal{D}_N^\varepsilon$ with $s$-particle marginals $f_N^{(s)}(t, Z_s)$ ($1 \le s \le N$). For $1 \le s \le N - 1$, define the collision operator $\mathcal{C}_{s, s+1}^\varepsilon$ (gain minus loss) acting on $(s+1)$-particle functions by

$$
(\mathcal{C}_{s, s+1}^\varepsilon g)(Z_s) = \sum_{i=1}^{s} \int_{\mathbb{S}^{d-1} \times \mathbb{R}^d} \big((v_{s+1} - v_i) \cdot \omega\big)_+\, \Big[g(Z_s^{(i)*}, x_i + \varepsilon \omega, v_{s+1}') - g(Z_s, x_i - \varepsilon \omega, v_{s+1})\Big]\, d\omega\, dv_{s+1},
$$

where $Z_s^{(i)*}$ replaces $v_i$ by $v_i'$ using the specular collision with $(v_{s+1}, \omega)$, and $(\cdot)_+ = \max(\cdot, 0)$.

**Theorem (BBGKY hierarchy).** For every $1 \le s \le N - 1$, the $s$-particle marginal $f_N^{(s)}$ satisfies the weak (and Duhamel integrated) *Bogoliubov–Born–Green–Kirkwood–Yvon (BBGKY) hierarchy* on $\mathcal{D}_s^\varepsilon$:

$$
\partial_t f_N^{(s)} + \sum_{i=1}^{s} v_i \cdot \nabla_{x_i} f_N^{(s)} = (N - s)\, \varepsilon^{d-1}\, \mathcal{C}_{s, s+1}^\varepsilon f_N^{(s+1)},
$$

with specular reflection boundary conditions on $\partial \mathcal{D}_s^\varepsilon$ and closure $f_N^{(N+1)} = 0$. Iterating the Duhamel formula generates the Dyson series expressing $f_N^{(s)}(t)$ in terms of collision trees of all orders $n \ge 0$ applied to the initial marginals $f_N^{(s+n)}(0)$.

## Depends on

- [Hard-sphere N-particle flow and s-particle marginals](hard-sphere-dynamics-and-marginals.md): $N$-particle hard-sphere flow $\Psi_N^t$ and $s$-particle marginals $f_N^{(s)}$

## Proof depends on

- [Hard-sphere N-particle flow and s-particle marginals](hard-sphere-dynamics-and-marginals.md): Green's divergence theorem on $\mathcal{D}_N^\varepsilon$ and symmetry of $f_N$

## Sources

- C. Cercignani, R. Illner, and M. Pulvirenti, *The Mathematical Theory of Dilute Gases*, Springer, 1994, Chapter 2, §2.3, [doi:10.1007/978-1-4419-8524-8](https://doi.org/10.1007/978-1-4419-8524-8).
- I. Gallagher, L. Saint-Raymond, and B. Texier, *From Newton to Boltzmann: Hard Spheres and Short-Range Potentials*, EMS, 2013, Chapter 4, [doi:10.4171/129](https://doi.org/10.4171/129).

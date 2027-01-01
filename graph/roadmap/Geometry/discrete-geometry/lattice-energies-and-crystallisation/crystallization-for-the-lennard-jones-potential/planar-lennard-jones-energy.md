# Lennard-Jones energy of finitely many points in the plane

Fix $r_0>0$ and let $V_{\mathrm{LJ}}(r)=\frac1{12}\left(\frac{r_0}{r}\right)^{12}-\frac16\left(\frac{r_0}{r}\right)^{6}$ for $r>0$, the Lennard-Jones potential, where $r_0$ is the equilibrium distance of two isolated particles. For $N\ge1$ and pairwise distinct points $x_1,\dots,x_N\in\mathbb R^2$ with the Euclidean norm $|\cdot|$, the energy is

$$
E_N(x_1,\dots,x_N)=\sum_{1\le i<j\le N}V_{\mathrm{LJ}}\bigl(|x_i-x_j|\bigr),
$$

with each unordered pair counted once and the empty sum for $N=1$ equal to $0$. Coincident points are not admitted, so no value of the potential at distance $0$ is used.

## Sources

- Xavier Blanc and Mathieu Lewin, *The crystallization conjecture: a review*, arXiv:1504.01153v2 (2015), §1.1, equations (1)–(3) and the discussion following (3), where the behavior of the potential at $r=0$ is called completely empirical. <https://arxiv.org/abs/1504.01153v2>

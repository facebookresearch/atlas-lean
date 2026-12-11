# Mayer f-function and Ursell cluster functions

For a continuum pair potential $\Phi$ at inverse temperature $\beta > 0$, the Mayer $f$-function $f(x,y) = e^{-\beta\Phi(x-y)} - 1$ expands the Boltzmann factor into graph sums whose connected components are the Ursell functions $\varphi_n^T$.

Let $d \ge 1$, $\beta > 0$, and let $\Phi : \mathbb{R}^d \to (-\infty, +\infty]$ be an even measurable pair potential with finite Mayer integrability constant

$$
C(\beta) := \int_{\mathbb{R}^d} \big|e^{-\beta \Phi(x)} - 1\big|\, dx < \infty.
$$

1. **Mayer $f$-function.** Define $f_\beta : \mathbb{R}^d \times \mathbb{R}^d \to [-1, +\infty)$ by

$$
f_\beta(x, y) = e^{-\beta \Phi(x - y)} - 1,
$$

with $e^{-\infty} = 0$ (so $f_\beta(x, y) = -1$ inside a hard core where $\Phi(x - y) = +\infty$). Then the $N$-particle Boltzmann factor expands over all simple graphs $G$ on vertex set $\{1, \dots, N\}$ as

$$
e^{-\beta U_N(x_1, \dots, x_N)} = \prod_{1 \le i < j \le N} \big(1 + f_\beta(x_i, x_j)\big) = \sum_{G \in \mathcal{G}_N} \prod_{\{i, j\} \in E(G)} f_\beta(x_i, x_j).
$$

2. **Ursell function (truncated cluster weight).** For each integer $n \ge 1$, let $\mathcal{C}_n$ be the set of connected simple graphs on $\{1, \dots, n\}$. The $n$-particle *Ursell function* is

$$
\varphi_n^T(x_1, \dots, x_n) = \sum_{G \in \mathcal{C}_n} \prod_{\{i, j\} \in E(G)} f_\beta(x_i, x_j),
$$

with $\varphi_1^T(x_1) = 1$ and $\varphi_2^T(x_1, x_2) = f_\beta(x_1, x_2)$. The $n$-th *Mayer cluster integral* is

$$
b_n(\beta) = \frac{1}{n!} \int_{(\mathbb{R}^d)^{n-1}} \varphi_n^T(0, x_2, \dots, x_n)\, dx_2 \cdots dx_n
$$

whenever the integral is absolutely convergent.

## Depends on

- [Ruelle stability, superstability, and temperedness of pair potentials](../../ensembles-and-thermodynamic-limit/ruelle-thermodynamic-limit/ruelle-stability-and-temperedness.md): even pair potential $\Phi$ and $N$-particle energy $U_N$

## Proof depends on

- [Ruelle stability, superstability, and temperedness of pair potentials](../../ensembles-and-thermodynamic-limit/ruelle-thermodynamic-limit/ruelle-stability-and-temperedness.md): pair energy factorization $e^{-\beta U_N} = \prod (1 + f_\beta)$

## Sources

- D. Ruelle, *Statistical Mechanics: Rigorous Results*, W. A. Benjamin, 1969, Chapter 4, §§4.4.1–4.4.3, [doi:10.1142/4090](https://doi.org/10.1142/4090).
- S. Friedli and Y. Velenik, *Statistical Mechanics of Lattice Systems*, Cambridge University Press, 2017, Chapter 5, §§5.3–5.4, [doi:10.1017/9781316882603](https://doi.org/10.1017/9781316882603).

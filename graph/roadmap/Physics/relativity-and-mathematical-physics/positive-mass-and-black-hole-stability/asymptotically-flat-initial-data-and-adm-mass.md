# Asymptotically flat manifolds and ADM mass

An asymptotically flat Riemannian $3$-manifold models an isolated gravitational system at spatial infinity; its Arnowitt–Deser–Misner (ADM) mass extracts the total gravitational energy from the asymptotic metric flux over large spheres.

Let $(M, g)$ be a smooth complete Riemannian $n$-manifold ($n \ge 3$; the classical physical case is $n = 3$). The manifold $(M, g)$ is **asymptotically flat** of decay order $\tau > \frac{n - 2}{2}$ (so $\tau > \frac{1}{2}$ in dimension $n = 3$) if there exist a compact subset $K \subset M$ and a diffeomorphism (asymptotically flat chart) $\Phi$ from $M \setminus K$ onto $\mathbb{R}^n \setminus \overline{B_R(0)}$ such that in the induced coordinates $x = (x^1, \dots, x^n)$ with $r = |x|$:

1. Metric decay: $g_{ij}(x) - \delta_{ij} = O(r^{-\tau})$, $\partial_k g_{ij}(x) = O(r^{-\tau - 1})$, and $\partial_k \partial_l g_{ij}(x) = O(r^{-\tau - 2})$ as $r \to \infty$.
2. Scalar curvature integrability: $R(g) \in L^1(M, d\mathrm{vol}_g)$.

(More generally, $(M, g)$ may have finitely many such ends; each end has its own mass.)

For an asymptotically flat end in dimension $n = 3$, the **ADM mass** (Arnowitt–Deser–Misner 1961) in the chart $\Phi$ is the sphere-flux limit

$$
m_{\mathrm{ADM}}(g) = \frac{1}{16\pi} \lim_{r \to \infty} \int_{S_r} \sum_{i, j = 1}^3 \left( \partial_j g_{ij} - \partial_i g_{jj} \right) \frac{x^i}{r}\, dS_r,
$$

where $S_r = \{|x| = r\}$ carries the Euclidean surface measure $dS_r$. In general dimension $n \ge 3$, the prefactor is $\frac{1}{2(n - 1)\omega_{n-1}}$, where $\omega_{n-1}$ is the volume of the unit $(n-1)$-sphere. For an $n$-dimensional initial data set $(M^n, g, k)$ with $k_{ij} = O(r^{-\tau-1})$ ($n \ge 3$), the **ADM linear momentum** $P = (P_1, \dots, P_n)$ is defined by (with prefactor $\frac{1}{(n - 1)\omega_{n-1}}$, equal to $\frac{1}{8\pi}$ when $n = 3$)

$$
P_i = \frac{1}{(n - 1)\omega_{n-1}} \lim_{r \to \infty} \int_{S_r} \sum_{j=1}^n \left( k_{ij} - (\operatorname{tr}_g k)\, g_{ij} \right) \frac{x^j}{r}\, dS_r.
$$

On the spatial Schwarzschild manifold $g = (1 + \frac{m}{2r})^4 \delta$ on $\mathbb{R}^3 \setminus \{0\}$, direct evaluation gives $\partial_j g_{ij} - \partial_i g_{jj} = 4m x_i r^{-3} + O(r^{-3})$, so $m_{\mathrm{ADM}}(g) = m$.

## Depends on

- [Vacuum Einstein constraint equations on a spacelike slice](../causal-hierarchy-and-einstein-cauchy-problem/einstein-constraint-equations.md)
- [Schwarzschild metric](../../physical-cosmology/black-holes/schwarzschild-metric.md)

## Proof depends on

None.

## Sources

- D. A. Lee, *Geometric Relativity*, Graduate Studies in Mathematics 201, AMS, 2019. https://doi.org/10.1090/gsm/201, Chapter 3, §3.1, Definition 3.5 and Definition 3.6 (asymptotically flat manifolds and ADM mass).
- R. Bartnik, "The mass of an asymptotically flat manifold", *Communications on Pure and Applied Mathematics* 39 (1986), 661–693. https://doi.org/10.1002/cpa.3160390505, §4 (asymptotically flat manifolds of order $\tau > (n-2)/2$ and ADM mass).

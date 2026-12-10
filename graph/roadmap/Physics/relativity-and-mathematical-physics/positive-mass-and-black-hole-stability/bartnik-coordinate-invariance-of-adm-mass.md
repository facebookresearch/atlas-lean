# Bartnik's coordinate invariance of the ADM mass

For an asymptotically flat Riemannian $n$-manifold ($n \ge 3$) of decay order $\tau > (n-2)/2$ with integrable scalar curvature, the ADM mass is finite and depends only on the intrinsic Riemannian geometry, not on the asymptotic chart.

Let $(M, g)$ be a smooth asymptotically flat Riemannian $n$-manifold ($n \ge 3$) with integrable scalar curvature $R(g) \in L^1(M)$. For any asymptotically flat coordinate chart $\Phi$ mapping $M \setminus K$ diffeomorphically onto $\mathbb{R}^n \setminus \overline{B_R(0)}$ of decay order $\tau > \frac{n - 2}{2}$ (in the weighted Sobolev space $W^{2, q}_{-\tau}$ with $q > n$, or in the $C^2_{-\tau}$ pointwise decay class), denote the ADM mass computed in $\Phi$ by $m_{\mathrm{ADM}}(g, \Phi)$.

**Theorem (Bartnik 1986; Chruściel 1986).** Under the hypotheses $\tau > \frac{n - 2}{2}$ and $R(g) \in L^1(M)$:

1. **Existence and finiteness:** The defining flux limit $m_{\mathrm{ADM}}(g, \Phi)$ exists and is finite (and equals the limit along any exhaustion by regular spheres whose radii tend to infinity).
2. **Coordinate invariance:** If $\Phi_1$ and $\Phi_2$ are any two asymptotically flat coordinate charts on the same end of $(M, g)$ of decay order $\tau > \frac{n - 2}{2}$, then

$$
m_{\mathrm{ADM}}(g, \Phi_1) = m_{\mathrm{ADM}}(g, \Phi_2).
$$

The decay threshold $\tau > \frac{n - 2}{2}$ (i.e. $\tau > \frac{1}{2}$ in $n = 3$) is sharp: at the borderline decay $\tau = \frac{1}{2}$, flat Euclidean $\mathbb{R}^3$ admits coordinate systems yielding arbitrary nonzero values for the ADM flux integral (Bartnik 1986, §4). Bartnik's proof constructs canonical harmonic coordinates at infinity ($\Delta_g y^k = 0$) and proves any two harmonic coordinate structures differ by a rigid Euclidean motion plus lower-order terms that vanish in the flux limit.

## Depends on

- [Asymptotically flat manifolds and ADM mass](asymptotically-flat-initial-data-and-adm-mass.md)

## Proof depends on

- [Asymptotically flat manifolds and ADM mass](asymptotically-flat-initial-data-and-adm-mass.md)

## Sources

- R. Bartnik, "The mass of an asymptotically flat manifold", *Communications on Pure and Applied Mathematics* 39 (1986), 661–693. https://doi.org/10.1002/cpa.3160390505, §4, Theorem 4.2 (finiteness and coordinate invariance of ADM mass for $\tau > (n-2)/2$).
- P. T. Chruściel, "Boundary conditions at spatial infinity from a Hamiltonian point of view", in *Topological Properties and Global Structure of Space-Time*, NATO ASI Series B 138, Plenum / Springer, 1986, pp. 49–59. https://doi.org/10.1007/978-1-4899-3626-4_5, §2 (independent proof of asymptotic coordinate invariance of ADM energy-momentum).
- D. A. Lee, *Geometric Relativity*, Graduate Studies in Mathematics 201, AMS, 2019. https://doi.org/10.1090/gsm/201, Chapter 3, §3.1, Theorem 3.10 (Bartnik's theorem via harmonic coordinates).

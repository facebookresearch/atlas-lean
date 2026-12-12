# Brown–Henneaux asymptotic symmetries of three-dimensional anti-de Sitter gravity

For three-dimensional general relativity with $\Lambda=-1/\ell^2$ and Brown–Henneaux asymptotically anti-de Sitter boundary conditions, the canonical charges of the asymptotic symmetries form two commuting Virasoro algebras, each with classical central charge $c=3\ell/(2G)$.

**Setting.** Work in units with the speed of light equal to $1$, with $G>0$ the three-dimensional Newton constant and $\ell>0$. For a [Lorentzian metric](../../../relativity-and-mathematical-physics/lorentzian-geometry-and-causal-structure/lorentzian-metric.md) $g$ on a three-manifold, the vacuum Einstein equations with cosmological constant $\Lambda=-1/\ell^2$ are $R_{\mu\nu}-\frac12Rg_{\mu\nu}+\Lambda g_{\mu\nu}=0$, equivalently $R_{\mu\nu}=-\frac{2}{\ell^2}g_{\mu\nu}$. Global $\mathrm{AdS}_3$ is, in coordinates $t\in\mathbb{R}$, $r>0$, $\varphi\in\mathbb{R}/2\pi\mathbb{Z}$,

$$
\bar g=-\Big(1+\frac{r^2}{\ell^2}\Big)dt^2+\Big(1+\frac{r^2}{\ell^2}\Big)^{-1}dr^2+r^2\,d\varphi^2 .
$$

The **Brown–Henneaux boundary conditions** admit metrics on $r>r_0$ whose deviation $g-\bar g$ has components

$$
\delta g_{tt},\ \delta g_{t\varphi},\ \delta g_{\varphi\varphi}=O(1),\qquad \delta g_{tr},\ \delta g_{r\varphi}=O(r^{-3}),\qquad \delta g_{rr}=O(r^{-4})
$$

as $r\to\infty$, the bounds holding uniformly in $(t,\varphi)$. An asymptotic symmetry is a vector field whose flow preserves these conditions; it is trivial if its canonical charge vanishes on every admissible solution.

**Theorem.**

1. Modulo trivial vector fields, the asymptotic symmetries are parametrized by pairs of smooth functions $T^+(x^+)$, $T^-(x^-)$ of the light-cone coordinates $x^\pm=t/\ell\pm\varphi$, $2\pi$-periodic in their arguments, and under the Lie bracket of vector fields they form the direct sum of two copies of the Lie algebra of smooth vector fields on the circle, whose Fourier modes span two copies of the Witt algebra.
2. Each asymptotic symmetry $\xi$ has a canonical generator $Q[\xi]$ in the Hamiltonian formulation, the bulk constraint term plus a surface integral at $r\to\infty$ that makes it differentiable, determined up to an additive constant. With the constants fixed so that every charge vanishes on global $\mathrm{AdS}_3$, the Poisson brackets of the generators close up to a central term, $\{Q[\xi],Q[\zeta]\}=Q[[\xi,\zeta]]+K[\xi,\zeta]$.
3. In the Fourier basis $L_m=Q[\xi^+_m]$, $\bar L_m=Q[\xi^-_m]$, where $\xi^\pm_m$ corresponds to $T^\pm=e^{imx^\pm}$ and $T^\mp=0$,

    $$
    i\{L_m,L_n\}=(m-n)L_{m+n}+\frac{c}{12}\,m(m^2-1)\,\delta_{m+n,0},\qquad
    i\{\bar L_m,\bar L_n\}=(m-n)\bar L_{m+n}+\frac{c}{12}\,m(m^2-1)\,\delta_{m+n,0},\qquad
    \{L_m,\bar L_n\}=0,
    $$

    with

    $$
    c=\frac{3\ell}{2G}.
    $$

So the Poisson algebra of charges is two commuting copies of the [Virasoro algebra](virasoro-lie-algebra.md) with equal central charge. The theorem is a classical statement about the canonical structure of three-dimensional gravity; its use in holographic dualities is outside the statement.

## Depends on

- [Lorentzian metric](../../../relativity-and-mathematical-physics/lorentzian-geometry-and-causal-structure/lorentzian-metric.md)
- [Virasoro Lie algebra](virasoro-lie-algebra.md)

## Proof depends on

- [Lorentzian metric](../../../relativity-and-mathematical-physics/lorentzian-geometry-and-causal-structure/lorentzian-metric.md)
- [Virasoro Lie algebra](virasoro-lie-algebra.md)

## Expansion

The node needs the Hamiltonian (ADM) formulation of three-dimensional gravity with negative cosmological constant, the Regge–Teitelboim construction of canonical generators with surface terms, and the general theorem that the Poisson brackets of such generators realize the asymptotic symmetry algebra up to a central extension. A good expansion states the boundary conditions as a planned definition page, then splits the theorem into: the asymptotic symmetry algebra is two copies of the vector fields on the circle; the canonical generators exist and are finite; and the central charge of each copy is $3\ell/(2G)$, computed from the variation of the generators about global $\mathrm{AdS}_3$.

## Sources

- J. D. Brown and M. Henneaux, "Central charges in the canonical realization of asymptotic symmetries: an example from three-dimensional gravity", *Communications in Mathematical Physics* 104 (1986), 207–226. [doi:10.1007/BF01211590](https://doi.org/10.1007/BF01211590)
- R. Penrose, *The Road to Reality: A Complete Guide to the Laws of the Universe*, Jonathan Cape, London, 2004, Chapter 31, §31.16.

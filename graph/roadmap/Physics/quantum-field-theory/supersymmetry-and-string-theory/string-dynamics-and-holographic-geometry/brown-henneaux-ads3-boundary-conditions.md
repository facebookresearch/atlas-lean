# Brown–Henneaux boundary conditions for three-dimensional anti-de Sitter gravity

The Brown–Henneaux boundary conditions single out the three-dimensional metrics that approach global $\mathrm{AdS}_3$ at large $r$, with a prescribed fall-off for each component of the deviation; an asymptotic symmetry is a vector field whose flow preserves them.

**Definition.** Work in units with the speed of light equal to $1$, and let $\ell>0$. For a [Lorentzian metric](../../../relativity-and-mathematical-physics/lorentzian-geometry-and-causal-structure/lorentzian-metric.md) $g$ on a three-manifold, with [Ricci curvature](../../../relativity-and-mathematical-physics/lorentzian-geometry-and-causal-structure/ricci.md) $R_{\mu\nu}$ and scalar curvature $R=g^{\mu\nu}R_{\mu\nu}$, the vacuum Einstein equations with cosmological constant $\Lambda=-1/\ell^2$ are $R_{\mu\nu}-\frac12Rg_{\mu\nu}+\Lambda g_{\mu\nu}=0$, equivalently $R_{\mu\nu}=-\frac{2}{\ell^2}g_{\mu\nu}$. Global $\mathrm{AdS}_3$ is, in coordinates $t\in\mathbb{R}$, $r>0$, $\varphi\in\mathbb{R}/2\pi\mathbb{Z}$,

$$
\bar g=-\Big(1+\frac{r^2}{\ell^2}\Big)dt^2+\Big(1+\frac{r^2}{\ell^2}\Big)^{-1}dr^2+r^2\,d\varphi^2 .
$$

The **Brown–Henneaux boundary conditions** admit metrics on $r>r_0$ whose deviation $g-\bar g$ has components

$$
\delta g_{tt},\ \delta g_{t\varphi},\ \delta g_{\varphi\varphi}=O(1),\qquad \delta g_{tr},\ \delta g_{r\varphi}=O(r^{-3}),\qquad \delta g_{rr}=O(r^{-4})
$$

as $r\to\infty$, the bounds holding uniformly in $(t,\varphi)$. An **asymptotic symmetry** is a vector field whose flow preserves these conditions.

## Depends on

- [Lorentzian metric](../../../relativity-and-mathematical-physics/lorentzian-geometry-and-causal-structure/lorentzian-metric.md)
- [Ricci curvature of a spacetime](../../../relativity-and-mathematical-physics/lorentzian-geometry-and-causal-structure/ricci.md)

## Proof depends on

None.

## Expansion

- The Lie derivative of a Lorentzian metric along a vector field, which makes precise when a flow preserves the boundary conditions.

## Sources

- G. Compère, *Advanced Lectures on General Relativity*, Lecture Notes in Physics 952, Springer, 2019 ([arXiv:1801.07064v2](https://arxiv.org/abs/1801.07064v2)), §2.2, equations (2.38), (2.49) and (2.65)–(2.70) (not read; unverified).
- R. Penrose, *The Road to Reality: A Complete Guide to the Laws of the Universe*, Jonathan Cape, London, 2004, Chapter 31, §31.16 (not read; unverified).

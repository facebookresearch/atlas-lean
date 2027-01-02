# The domino problem on the patch blueprint is undecidable in dimension at least 2

For a set of punctured tiles of $\mathbb{R}^d$ admitting a tiling, with finite local complexity and $d \ge 2$, the domino problem of its patch blueprint is undecidable, and so is the domino problem of each of its models.

**Proposition (Barbieri and Bitar).** Let $d \ge 2$, let $\mathcal{P}$ be a set of [punctured tiles](punctured-tiles-and-finite-local-complexity.md) of $\mathbb{R}^d$ with finite local complexity such that $\Omega(\mathcal{P}) \ne \varnothing$, let $K \ge 117$ and $L \ge 2K + 14$ be integers, and let $\Gamma = \Gamma(\mathcal{P}, K, L)$ be the [patch blueprint](patch-blueprint-of-punctured-tiles.md). Then ([domino problems of a blueprint](subshifts-and-the-domino-problem-on-a-blueprint.md)):

1. the $\Gamma$-domino problem is undecidable;
2. for every model $\varphi \in \mathcal{M}(\Gamma)$, the $\varphi$-domino problem is undecidable.

(Proposition 6.13 of the source.)

## Depends on

- [The patch blueprint of a set of punctured tiles](patch-blueprint-of-punctured-tiles.md)
- [Subshifts of finite type on a blueprint and its domino problem](subshifts-and-the-domino-problem-on-a-blueprint.md)

## Proof depends on

- [The domino problems of quasi-isometric finitely presented blueprints with nonempty model spaces are many-one equivalent](domino-problem-is-a-quasi-isometry-invariant.md)
- [The domino problem of a minimal blueprint reduces to the domino problem of a quasi-isometric model](domino-problem-reduces-to-a-quasi-isometric-model.md)
- [The models of the patch blueprint are the punctured tilings](models-of-the-patch-blueprint-are-punctured-tilings.md)
- [The tiling problem is undecidable](../the-tiling-problem-is-undecidable.md)
- [The group Z^n is quasi-isometric to Euclidean space R^n](../../../../Geometry/geometric-group-theory/actions-and-coarse-geometry/quasi-isometric-groups/free-abelian-groups-are-quasi-isometric-to-euclidean-space.md)
- [Decidability transfers along mapping reductions](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Expansion

The source shows that every model graph of $\Gamma$ is quasi-isometric to $\mathbb{R}^d$. For a model $\varphi$, the map $f(\underline{w}_\Gamma) = \mathrm{val}(w)$ on the vertices of $G(\Gamma, \varphi)$ is well defined (Lemma 6.3); $\|f(x) - f(y)\| \le 3\rho\, d(x, y)$ by the bound on the valuations of generators; $\rho\, d(x, y) - \rho \le \|f(x) - f(y)\|$ by the interpolation lemma (Lemma 6.4) applied to the tiling $\Psi^{-1}(\varphi)$ of the [correspondence](models-of-the-patch-blueprint-are-punctured-tilings.md); and every point of $\mathbb{R}^d$ lies within $\rho$ of the image. As [$\mathbb{Z}^d$ is quasi-isometric to $\mathbb{R}^d$](../../../../Geometry/geometric-group-theory/actions-and-coarse-geometry/quasi-isometric-groups/free-abelian-groups-are-quasi-isometric-to-euclidean-space.md), and the blueprint of the group $\mathbb{Z}^d$ has a single model and is therefore minimal, the undecidability of the domino problem of $\mathbb{Z}^d$ for $d \ge 2$ transfers to $\Gamma$ by the invariance theorem and to each model by the reduction to a quasi-isometric model. The paths that give the lower bound also make $\Gamma$ strongly connected, which both theorems assume. A complete expansion states the quasi-isometry of the model graphs with $\mathbb{R}^d$ and Lemmas 6.3 and 6.4 as pages and links them. It also adds a page for the undecidability of the nearest-neighbor domino problem of $\mathbb{Z}^d$ for every $d \ge 2$, from a source that settles it; the linked tiling page covers $d = 2$.

## Sources

- S. Barbieri and N. Bitar, "A general framework for quasi-isometries in symbolic dynamics beyond groups", *Journal of Modern Dynamics* 22:417–467, 2026, doi:10.3934/jmd.2026011; read in arXiv:2504.05194v2, with the numbering of that version: Proposition 6.13 of Section 6.4 (The domino problem on geometric tilings) with its proof, and Lemmas 6.3 and 6.4.

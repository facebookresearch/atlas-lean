# Submersions

Let $\mathbb{K}$ be a nontrivially normed field, let $n\in\mathbb{N}\cup\{\infty,\omega\}$, and let $E$ and $E'$ be normed $\mathbb{K}$-vector spaces carrying models with corners $I$ on $E$ (with model space $H$) and $J$ on $E'$ (with model space $G$). Let $M$ and $N$ be topological spaces with atlases of charts with values in $H$ and in $G$ respectively. A map $f:M\to N$ is a $C^n$ submersion when there is one normed $\mathbb{K}$-vector space $F$ such that for every $x\in M$ there exist a continuous linear isomorphism $L:E\to E'\times F$, a chart $\varphi$ of $M$ in the maximal $C^n$ atlas for $I$ with $x$ in its domain, and a chart $\psi$ of $N$ in the maximal $C^n$ atlas for $J$ with $f(x)$ in its domain, such that $f$ maps the domain of $\varphi$ into the domain of $\psi$ and

$$
(J\circ\psi)\circ f\circ(I\circ\varphi)^{-1}(u)=\mathrm{pr}_1(L(u))
$$

for every $u$ in the target of the extended chart $I\circ\varphi$, where $\mathrm{pr}_1:E'\times F\to E'$ is the first projection.

The space $F$ is the same at every point; $L$, $\varphi$ and $\psi$ may depend on $x$. Here a chart of $M$ belongs to the maximal $C^n$ atlas when it is compatible, in the sense of the $C^n$ groupoid of $I$, with every chart of the given atlas of $M$; likewise for $N$ and $J$. The target of the extended chart $I\circ\varphi$ is the set of $u$ in the range of $I$ with $I^{-1}(u)$ in $\operatorname{target}(\varphi)$, the image of the domain of $\varphi$. No differentiability of $f$ and no manifold condition on $M$ or $N$ is assumed beyond this.

## Sources

- Mathlib, [`Manifold.IsSubmersion`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/Submersion.lean#L553 "Manifold.IsSubmersion").

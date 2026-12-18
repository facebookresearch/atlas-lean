# Charted space structure

Let $H$ and $M$ be topological spaces. A structure of charted space on $M$ modelled on $H$ consists of:

1. a set $\mathcal A$ of open partial homeomorphisms from $M$ to $H$, the atlas; an open partial homeomorphism $e$ is a homeomorphism from an open subset $\operatorname{source}(e)$ of $M$ onto an open subset $\operatorname{target}(e)$ of $H$;
2. for each $x\in M$, an open partial homeomorphism $\varphi_x$ from $M$ to $H$, the preferred chart at $x$;

such that, for every $x\in M$, $x\in\operatorname{source}(\varphi_x)$ and $\varphi_x\in\mathcal A$.

The model space $H$ is an explicit part of the structure, so one space $M$ can be charted over several model spaces. Nothing is required of the transition maps between charts.

## Sources

- Mathlib, [`ChartedSpace`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/ChartedSpace.lean#L141 "ChartedSpace").

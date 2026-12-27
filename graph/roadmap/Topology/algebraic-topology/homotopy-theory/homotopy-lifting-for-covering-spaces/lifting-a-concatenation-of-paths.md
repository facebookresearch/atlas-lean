# Lifting a concatenation of paths

Let $p:E\to X$ be a covering map of topological spaces. For a continuous path $\gamma:[0,1]\to X$ and $a\in E$ with $p(a)=\gamma(0)$, write $L_a(\gamma)$ for the lift starting at $a$, as in [Recognizing a path lift](recognizing-a-path-lift.md).

Let $\alpha,\beta:[0,1]\to X$ be continuous paths with $\alpha(1)=\beta(0)$, and let $e\in E$ satisfy $p(e)=\alpha(0)$. Put $A=L_e(\alpha)$. Then the following equality holds as parametrized paths:

$$
L_e(\alpha*\beta)=A*L_{A(1)}(\beta).
$$

Here $\alpha*\beta$ traverses $\alpha(2t)$ for $0\le t\le 1/2$ and $\beta(2t-1)$ for $1/2<t\le 1$, with the same convention upstairs. No global surjectivity of $p$ is assumed.

## Sources

- Mathlib, [`IsCoveringMap.liftPath_trans`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Homotopy/Lifting.lean#L279 "IsCoveringMap.liftPath_trans").
- Concatenation: [`Path.trans`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Path.lean#L277 "Path.trans").

# Extending continuously by clamping to a closed interval

Let $a\le b$ in a linear order $X$ with its order topology, let $Y$ be a topological space and let $f:[a,b]\to Y$. Extend $f$ to $X$ by giving it the value $f(a)$ below $a$ and $f(b)$ above $b$. The extension is continuous if and only if $f$ is continuous on its domain with the subspace topology.

## Sources

Source: Mathlib, [`continuous_IccExtend_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Order/ProjIcc.lean#L41 "continuous_IccExtend_iff").

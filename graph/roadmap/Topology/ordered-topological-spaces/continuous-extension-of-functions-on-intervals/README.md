# Continuous extension of functions on intervals

Let $a\le b$ in a linear order $X$ with its order topology, let $Y$ be a topological space and let $f:[a,b]\to Y$. Extend $f$ to $X$ by giving it the value $f(a)$ below $a$ and $f(b)$ above $b$. The extension is continuous if and only if $f$ is continuous on its domain with the subspace topology.

## Idea

The projection that clamps a point between the endpoints is continuous and is the identity on the interval. Composing with it gives the extension; restricting recovers the original map.

## Statements

- [Extending continuously by clamping to a closed interval (`continuous_IccExtend_iff`)](extending-continuously-by-clamping-to-a-closed-i.md)

## In Mathlib

- [Extension from an open interval to its closure using one-sided endpoint limits in a regular target and a densely ordered domain](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Order/ExtendFrom.lean#L31 "continuousOn_Icc_extendFrom_Ioo")

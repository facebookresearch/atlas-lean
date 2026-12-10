# The greatest fixed point of a monotone map on a complete lattice

Let $\alpha$ be a complete lattice and $f : \alpha \to \alpha$ a monotone map. Then the [greatest fixed point](gfp.md) $\operatorname{gfp} f = \sup\{a \in \alpha : a \le f(a)\}$ is a fixed point of $f$ and $a \le \operatorname{gfp} f$ for every fixed point $a$ of $f$: it is the greatest element of the set of fixed points of $f$.

## Sources

- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`OrderHom.isGreatest_gfp`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/FixedPoints.lean#L120 "OrderHom.isGreatest_gfp").

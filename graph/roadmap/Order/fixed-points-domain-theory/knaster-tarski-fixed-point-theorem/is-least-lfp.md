# The least fixed point of a monotone map on a complete lattice

Let $\alpha$ be a complete lattice and $f : \alpha \to \alpha$ a monotone map. Then the [least fixed point](lfp.md) $\operatorname{lfp} f = \inf\{a \in \alpha : f(a) \le a\}$ is a fixed point of $f$, $f(\operatorname{lfp} f) = \operatorname{lfp} f$, and $\operatorname{lfp} f \le a$ for every fixed point $a$ of $f$: it is the least element of the set of fixed points of $f$.

## Sources

- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`OrderHom.isLeast_lfp`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/FixedPoints.lean#L86 "OrderHom.isLeast_lfp").

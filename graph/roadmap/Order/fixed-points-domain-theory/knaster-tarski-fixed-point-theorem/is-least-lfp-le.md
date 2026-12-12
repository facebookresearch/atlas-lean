# The least fixed point is the least pre-fixed point

Let $\alpha$ be a complete lattice and $f : \alpha \to \alpha$ a monotone map. Then $\operatorname{lfp} f$ is the least element of the set $\{a \in \alpha : f(a) \le a\}$ of pre-fixed points of $f$: it satisfies $f(\operatorname{lfp} f) \le \operatorname{lfp} f$, and $\operatorname{lfp} f \le a$ whenever $f(a) \le a$.

## Sources

- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`OrderHom.isLeast_lfp_le`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/FixedPoints.lean#L83 "OrderHom.isLeast_lfp_le").

# Least fixed point of a monotone map

For a complete lattice $\alpha$ and a monotone map $f : \alpha \to \alpha$, $\operatorname{lfp} f = \inf\{a \in \alpha : f(a) \le a\}$, the infimum of the pre-fixed points of $f$. The assignment $f \mapsto \operatorname{lfp} f$ is itself monotone: if $f(a) \le g(a)$ for all $a$, then $\operatorname{lfp} f \le \operatorname{lfp} g$.

## Sources

- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`OrderHom.lfp`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/FixedPoints.lean#L49 "OrderHom.lfp").

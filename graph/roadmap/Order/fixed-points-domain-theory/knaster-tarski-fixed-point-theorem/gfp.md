# Greatest fixed point of a monotone map

For a complete lattice $\alpha$ and a monotone map $f : \alpha \to \alpha$, $\operatorname{gfp} f = \sup\{a \in \alpha : a \le f(a)\}$, the supremum of the post-fixed points of $f$. The assignment $f \mapsto \operatorname{gfp} f$ is itself monotone: if $f(a) \le g(a)$ for all $a$, then $\operatorname{gfp} f \le \operatorname{gfp} g$.

## Sources

- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`OrderHom.gfp`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/FixedPoints.lean#L54 "OrderHom.gfp").

# Initial segment embeddings preserve and reflect covers

Let $f$ be an initial segment embedding between partial orders, for their strict comparisons. For any $a,b$ in its source, $f(b)$ covers $f(a)$ if and only if $b$ covers $a$. On the source side this means $a<b$ and no source element $c$ satisfies $a<c<b$. On the target side it means $f(a)<f(b)$ and no target element $y$ satisfies $f(a)<y<f(b)$.

## Sources

- Mathlib, [`InitialSeg.apply_covBy_apply_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/SuccPred/InitialSeg.lean#L26 "InitialSeg.apply_covBy_apply_iff").

# Kernel of an induced map of additive quotients

Let $G$ and $H$ be groups written additively, not necessarily abelian. Let $N$ be a normal subgroup of $G$ and $M$ a normal subgroup of $H$. Suppose that $f:G\to H$ is a homomorphism with $N\subseteq f^{-1}(M)$.

Write $\pi_N:G\to G/N$ for the quotient map and $\bar f:G/N\to H/M$ for the induced homomorphism $g+N\mapsto f(g)+M$. Then, as subgroups of $G/N$,

$$
\ker(\bar f)=\pi_N\bigl(f^{-1}(M)\bigr).
$$

In other words, the kernel consists of the classes of elements that $f$ sends into $M$. Neither normal subgroup needs to be proper.

## Sources

- Mathlib, [`QuotientAddGroup.ker_map`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/QuotientGroup/Defs.lean#L333 "QuotientAddGroup.ker_map"), generated from `QuotientGroup.ker_map` by `@[to_additive]`.

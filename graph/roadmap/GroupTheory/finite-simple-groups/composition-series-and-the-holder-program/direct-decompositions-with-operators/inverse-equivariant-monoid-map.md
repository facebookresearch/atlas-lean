# Inverse of an equivariant monoid isomorphism

Let a monoid $M$ act on monoids $U$ and $V$ by monoid endomorphisms. Let $f:U\to V$ be a monoid
homomorphism satisfying $f(m\cdot u)=m\cdot f(u)$ for all $m\in M$ and $u\in U$. Suppose a function
$g:V\to U$ satisfies $g(f(u))=u$ for every $u\in U$ and $f(g(v))=v$ for every $v\in V$.

The function $g$ then carries the structure of an $M$-equivariant monoid homomorphism from $V$ to $U$:
it preserves the identity and products and satisfies $g(m\cdot v)=m\cdot g(v)$ for all $m\in M$ and $v\in V$.

## Sources

- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`MulDistribMulActionHom.inverse`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/GroupAction/Hom.lean#L845-L847 "MulDistribMulActionHom.inverse").

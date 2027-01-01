# Generators of a product of left ideals

Let $R$ be a semiring with identity, not necessarily commutative. For a subset $S$ of $R$, write $\langle S\rangle$ for the left ideal it generates. Let $S,T\subseteq R$ and suppose $\langle S\rangle$ is two-sided, that is, also closed under right multiplication by elements of $R$. Then

$$
\langle S\rangle\,\langle T\rangle
=\langle\{st:s\in S,\ t\in T\}\rangle.
$$

The product on the left consists of finite sums of products with the first factor in $\langle S\rangle$ and the second in $\langle T\rangle$. If either generating set is empty, both sides are the zero ideal.

## Sources

- The Mathlib Community, *mathlib4*, [`Ideal.span_mul_span`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/Operations.lean#L406-L408), revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

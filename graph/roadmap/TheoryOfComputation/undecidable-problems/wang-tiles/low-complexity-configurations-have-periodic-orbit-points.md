# Low-complexity configurations have periodic points in their orbit closures

Let $A$ be a finite alphabet and $c\in A^{\mathbb Z^2}$. For $u\in\mathbb Z^2$, write $\tau_u(c)(x)=c(x-u)$, and let $\overline{O(c)}$ be the closure of $\{\tau_u(c):u\in\mathbb Z^2\}$ in the product topology.

If there are positive integers $n,m$ such that

$$
\left|L_{D_{n,m}}(c)\right|\le nm,
$$

then $\overline{O(c)}$ contains a configuration invariant under translation by some nonzero vector in $\mathbb Z^2$.

## Depends on

- [Subshifts from allowed rectangular patterns](allowed-rectangular-pattern-subshifts.md)

## Expansion

The source proves this through its Theorem 4, which removes one-sided directions of determinism, and Propositions 19 and 20, which handle the fully deterministic and two-sided non-deterministic cases. Those results and the chain of lemmas supporting them need pages before this theorem is ready.

## Sources

- J. Kari and E. Moutot, "Decidability and periodicity of low complexity tilings", *Theory of Computing Systems* 67(1):125–148, 2023 (online 2021), doi:10.1007/s00224-021-10063-8; read in arXiv:1904.01267v2: Theorem 5 in Section 3 and its proof at the end of Section 5, using Theorem 4 and Propositions 19 and 20.

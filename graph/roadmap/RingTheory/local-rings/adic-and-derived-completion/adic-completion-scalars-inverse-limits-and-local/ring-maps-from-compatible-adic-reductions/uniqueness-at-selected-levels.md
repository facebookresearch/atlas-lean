# The chosen reductions uniquely determine the lifted ring map

Let $R$ be a unital semiring whose multiplication need not be associative or commutative. Let $S$ be a commutative ring with identity and $I$ an ideal of $S$. Assume $S$ is $I$-adically separated and complete: its natural map to $\varprojlim_n S/I^n$ is bijective. Write $q_n:S\to S/I^n$ for reduction, with $I^0=S$. Let $a:\mathbb N\to\mathbb N$ be strictly increasing. For every $n\ge0$, let $g_n:R\to S/I^{a(n)}$ preserve zero, one, addition and multiplication. Suppose that reducing $g_{n+1}$ modulo $I^{a(n)}$ gives $g_n$. Write $G:R\to S$ for the cofinal lift. If a unital homomorphism $H:R\to S$ satisfies $q_{a(n)}\circ H=g_n$ for every $n$, then $H=G$. There is no additional agreement to verify at the omitted exponents.

## Sources

- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [IsAdicComplete.StrictMono.eq_liftRingHom](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/AdicCompletion/RingHom.lean#L184 "IsAdicComplete.StrictMono.eq_liftRingHom").

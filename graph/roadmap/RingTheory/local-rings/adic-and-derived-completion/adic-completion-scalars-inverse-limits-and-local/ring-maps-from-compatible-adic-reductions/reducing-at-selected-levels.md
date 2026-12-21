# Reduction at a selected power returns the original map

Let $R$ be a unital semiring whose multiplication need not be associative or commutative. Let $S$ be a commutative ring with identity and $I$ an ideal of $S$. Assume $S$ is $I$-adically separated and complete: its natural map to $\varprojlim_n S/I^n$ is bijective. Write $q_n:S\to S/I^n$ for reduction, with $I^0=S$. Let $a:\mathbb N\to\mathbb N$ be strictly increasing. For every $n\ge0$, let $g_n:R\to S/I^{a(n)}$ preserve zero, one, addition and multiplication. Suppose that reducing $g_{n+1}$ modulo $I^{a(n)}$ gives $g_n$. Let $G:R\to S$ be the lift from these selected powers. Then at every index $n$,

$$q_{a(n)}\circ G=g_n\quad\text{as maps }R\to S/I^{a(n)}.$$

The modulus here is $I^{a(n)}$, not $I^n$: the identity returns the originally supplied map, not a further reduction of it.

## Sources

- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [IsAdicComplete.StrictMono.mk_comp_liftRingHom](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/AdicCompletion/RingHom.lean#L180 "IsAdicComplete.StrictMono.mk_comp_liftRingHom").

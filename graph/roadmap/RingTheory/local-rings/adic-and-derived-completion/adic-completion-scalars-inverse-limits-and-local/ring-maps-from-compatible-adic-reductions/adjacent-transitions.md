# Adjacent compatibility implies compatibility between all chosen powers

Let $R$ be a unital semiring whose multiplication need not be associative or commutative. Let $S$ be a commutative ring with identity and $I$ an ideal of $S$. Let $a:\mathbb N\to\mathbb N$ be strictly increasing. For every $n\ge0$, let $g_n:R\to S/I^{a(n)}$ preserve zero, one, addition and multiplication. Suppose that reducing $g_{n+1}$ modulo $I^{a(n)}$ gives $g_n$.

For every $m\le n$, let $\rho_{a(n),a(m)}:S/I^{a(n)}\to S/I^{a(m)}$ be reduction. Then

$$\rho_{a(n),a(m)}\circ g_n=g_m.$$

This statement concerns only the transition maps. It assumes neither separation nor completeness of $S$.

## Sources

- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [IsAdicComplete.StrictMono.factorPow_comp_eq_of_factorPow_comp_succ_eq'](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/AdicCompletion/RingHom.lean#L151 "IsAdicComplete.StrictMono.factorPow_comp_eq_of_factorPow_comp_succ_eq'").

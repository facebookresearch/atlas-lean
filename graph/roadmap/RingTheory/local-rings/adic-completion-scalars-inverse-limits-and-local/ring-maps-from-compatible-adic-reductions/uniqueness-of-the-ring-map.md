# A ring map with the prescribed reductions is the lift

Let $R$ be a unital semiring whose multiplication need not be associative or commutative. Let $S$ be a commutative ring with identity and $I$ an ideal of $S$. Assume $S$ is $I$-adically separated and complete: its natural map to $\varprojlim_n S/I^n$ is bijective. Write $q_n:S\to S/I^n$ for reduction, with $I^0=S$. For each $n\ge0$ let $f_n:R\to S/I^n$ preserve zero, one, addition and multiplication. For $m\le n$ suppose that $\rho_{nm}\circ f_n=f_m$, where $\rho_{nm}:S/I^n\to S/I^m$ is the quotient map. Let $F:R\to S$ denote the lift of $(f_n)$. If another unital homomorphism $H:R\to S$ satisfies $q_n\circ H=f_n$ for every $n$, then $H=F$. The assumption compares the maps after reduction at every level, not just at the first quotient.

## Sources

- A. Altman and S. Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, (22.5), pp. 131–132, for uniqueness in the universal property of the inverse limit of modules; not for the semiring-source formulation.
- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [IsAdicComplete.eq_liftRingHom](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/AdicCompletion/RingHom.lean#L93 "IsAdicComplete.eq_liftRingHom").

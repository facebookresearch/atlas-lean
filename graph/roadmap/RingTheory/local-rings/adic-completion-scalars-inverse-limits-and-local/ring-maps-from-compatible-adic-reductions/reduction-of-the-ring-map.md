# Reducing the lifted ring map recovers each prescribed map

Let $R$ be a unital semiring whose multiplication need not be associative or commutative. Let $S$ be a commutative ring with identity and $I$ an ideal of $S$. Assume $S$ is $I$-adically separated and complete: its natural map to $\varprojlim_n S/I^n$ is bijective. Write $q_n:S\to S/I^n$ for reduction, with $I^0=S$. For each $n\ge0$ let $f_n:R\to S/I^n$ preserve zero, one, addition and multiplication. For $m\le n$ suppose that $\rho_{nm}\circ f_n=f_m$, where $\rho_{nm}:S/I^n\to S/I^m$ is the quotient map. Let $F:R\to S$ be the map obtained from the compatible residue tuples. Then for every $n\in\mathbb N$,

$$q_n\circ F=f_n\quad\text{as homomorphisms }R\to S/I^n.$$

This includes $n=0$, when the quotient is the zero ring.

## Sources

- A. Altman and S. Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, (22.5), p. 131, for the projection equations of the inverse-limit map in the category of modules. The ring-homomorphism identity here is the pinned result.
- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [IsAdicComplete.mk_comp_liftRingHom](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/AdicCompletion/RingHom.lean#L75 "IsAdicComplete.mk_comp_liftRingHom").

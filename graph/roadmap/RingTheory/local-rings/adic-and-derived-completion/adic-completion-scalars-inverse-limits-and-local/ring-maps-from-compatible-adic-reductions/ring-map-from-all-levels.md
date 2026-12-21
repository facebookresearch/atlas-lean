# Building a ring map from its adic reductions

Let $R$ be a unital semiring whose multiplication need not be associative or commutative. Let $S$ be a commutative ring with identity and $I$ an ideal of $S$. Assume $S$ is $I$-adically separated and complete: its natural map to $\varprojlim_n S/I^n$ is bijective. Write $q_n:S\to S/I^n$ for reduction, with $I^0=S$. For each $n\ge0$ let $f_n:R\to S/I^n$ preserve zero, one, addition and multiplication. For $m\le n$ suppose that $\rho_{nm}\circ f_n=f_m$, where $\rho_{nm}:S/I^n\to S/I^m$ is the quotient map.

The **lift** of this family is the homomorphism $F:R\to S$ defined as follows. For $x\in R$, take the compatible tuple $(f_n(x))_{n\ge0}$ in the inverse limit and apply the inverse of the natural map from $S$. This construction takes its values in $S$ itself. No completeness or topology on $R$ is required.

## Sources

- J. S. Milne, [*A Primer of Commutative Algebra*](https://www.jmilne.org/math/xnotes/CA.pdf), v4.03 (23 March 2020), §24, p. 108, opening description of ring completion as an inverse limit and Lemma 24.1 for filtered modules. The homomorphism with the stated semiring source is the pinned construction.
- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [IsAdicComplete.liftRingHom](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/AdicCompletion/RingHom.lean#L48 "IsAdicComplete.liftRingHom").

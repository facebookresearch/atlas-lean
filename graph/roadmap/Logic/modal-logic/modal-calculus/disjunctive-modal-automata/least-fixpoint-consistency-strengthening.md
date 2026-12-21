# Consistency-preserving strengthening of a least-fixpoint unfolding

Let $G$ and $F$ be modal μ-calculus formulas and $X$ a fixpoint variable. Assume that $X$ is not free in $G$ and that every free occurrence of $X$ in $F$ is positive. Call a formula $A$ consistent if $A\to\bot$ is not derivable in Kozen’s system, where $\bot$ is the false formula. If $G\land\mu X.F$ is consistent, then so is $G\land F[(\mu X.(\neg G\land F))/X]$, where the substitution is capture-avoiding.

## Depends on

- [Formulas of the modal μ-calculus](../mu-formula.md)
- [Kozen’s proof system for the modal μ-calculus](kozen-modal-mu-proof-system.md)

## Proof depends on

None.

## Sources

- J. Bradfield and C. Stirling, “Modal mu-calculi,” Handbook of Modal Logic, Elsevier (2007), pp. 721–756, doi:10.1016/S1570-2464(07)80015-2; authors’ preprint, Section 6, p. 21 (consistency form), and Proposition 5.1, p. 17 (parallel argument for satisfiability).

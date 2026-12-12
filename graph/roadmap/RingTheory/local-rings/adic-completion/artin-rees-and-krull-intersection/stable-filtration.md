# Stable ideal filtrations

Let $I$ be an ideal of a commutative ring $A$ with identity, $M$ an $A$-module, and $(F_n)_{n\geq0}$ a decreasing sequence of submodules of $M$ with $IF_n\subseteq F_{n+1}$ for every $n$ (here $F_0$ need not equal $M$). The filtration is **stable** if there is an index $c\geq 0$ such that $F_{n+1}=I F_n$ for every $n\geq c$.

## Remarks

For the alternative characterization in Altman–Kleiman §20.11, see [the equivalent power formula](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Filtration.lean#L208 "Ideal.Filtration.stable_iff_exists_pow_smul_eq_of_ge"). Mathlib does not require $F_0=M$.

## Sources

- Allen Altman and Steven Kleiman, *A Term of Commutative Algebra*, [September 3, 2012 version](https://web.mit.edu/18.705/www/12Nts.pdf), §20.11, p. 103, for filtrations with $F_0=M$; the definition here drops that condition, as Mathlib does.
- Formal statement: [Ideal.Filtration.Stable](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Filtration.lean#L172 "Ideal.Filtration.Stable").

# Stable filtrations give the adic topology

Let $I$ be an ideal in a commutative ring $A$ with identity and $(F_n)_{n\geq0}$ a stable
$I$-filtration of an $A$-module $M$. For each $x\in M$, the cosets $x+F_n$ give the same
neighborhood basis up to refinement as the cosets $x+I^nM$: each neighborhood from either
family contains one from the other. The topology defined by the filtration is therefore
the $I$-adic topology on $M$.

## Remarks

For two stable filtrations $F,G$ with the same zeroth stage, Mathlib gives a uniform shift $c$ with $F_{n+c}\subseteq G_n$ and $G_{n+c}\subseteq F_n$ for every $n$. Here $G_n=I^nM$ is the adic filtration, so both zeroth stages are $M$. These are the two refinements of the coset bases at each point.

## Sources

- Allen Altman and Steven Kleiman, *A Term of Commutative Algebra*, [September 3, 2012 version](https://web.mit.edu/18.705/www/12Nts.pdf), §22.1, p. 115, comparison of the two filtrations.
- Formal statement: [Ideal.Filtration.Stable.bounded_difference](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Filtration.lean#L226 "Ideal.Filtration.Stable.bounded_difference").

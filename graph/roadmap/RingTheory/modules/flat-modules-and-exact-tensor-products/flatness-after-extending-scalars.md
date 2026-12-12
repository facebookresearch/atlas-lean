# Flatness after extension of scalars

Let $R\to S$ be a homomorphism of commutative semirings, and let $M$ be a flat $R$-semimodule. Suppose $N$ is an $S$-semimodule with the compatible restricted $R$-action and $f:M\to N$ is $R$-linear. If the induced $S$-linear map $S\otimes_R M\to N$, given by $s\otimes m\mapsto s f(m)$, is an isomorphism, then $N$ is flat over $S$.

## Sources

- A. Altman and S. Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), edition of 1 September 2013, Exercise (9.11), p. 55, and its solution, p. 189, for scalar extension by tensor product over commutative rings. The declaration allows commutative semirings and any realization of the base change.
- Mathlib: [Module.Flat.isBaseChange](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Flat/Stability.lean#L99 "Module.Flat.isBaseChange").

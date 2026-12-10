# Quotients of Noetherian modules are Noetherian

Let $R$ be a commutative ring with identity. If $M$ is a Noetherian $R$-module and $N$ is any submodule, then $M/N$ is Noetherian as an $R$-module. Thus every submodule of this quotient has a finite set of generators over $R$.

## Remarks

The source uses a single ring of scalars. The Mathlib quotient instance specializes to that case by taking its two scalar rings equal.

## Sources

- Allen Altman and Steven Kleiman, *A Term of Commutative Algebra*, 1 September 2013, <https://web.mit.edu/18.705/www/13Ed.pdf>, Proposition (16.16)(2), forward direction and first proof, p. 98.
- The mathlib Community, *mathlib4*, revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [isNoetherian_quotient](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Noetherian/Basic.lean#L84 "isNoetherian_quotient").

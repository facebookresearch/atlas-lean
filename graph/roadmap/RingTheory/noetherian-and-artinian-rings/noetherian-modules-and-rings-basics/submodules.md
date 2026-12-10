# Submodules inherit the Noetherian property

Let $R$ be a commutative ring with identity. Suppose $M$ is a Noetherian $R$-module, meaning that every submodule of $M$ has a finite generating set. For each submodule $N\subseteq M$, the module $N$ with the inherited action of $R$ is Noetherian.

## Remarks

The pinned instance also applies to semimodules over a semiring, without commutativity of multiplication.

## Sources

- Allen Altman and Steven Kleiman, *A Term of Commutative Algebra*, 1 September 2013, <https://web.mit.edu/18.705/www/13Ed.pdf>, Proposition (16.16)(2), forward direction and first proof, p. 98.
- The mathlib Community, *mathlib4*, revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [isNoetherian_submodule'](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Noetherian/Defs.lean#L95 "isNoetherian_submodule'").

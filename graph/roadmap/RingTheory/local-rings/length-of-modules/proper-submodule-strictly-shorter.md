# A proper submodule has smaller length under both chain conditions

Let $R$ be an associative ring with identity and $M$ a left $R$-module. Assume $M$ is both Artinian and Noetherian: its descending and ascending chains of submodules both stabilize. If $N$ is a proper submodule of $M$, then

$$\ell_R(N)<\ell_R(M).$$

No chain condition on the ring itself is assumed.

## Sources

- Allen Altman and Steven Kleiman, *A Term of Commutative Algebra*, 1 September 2013, <https://web.mit.edu/18.705/www/13Ed.pdf>, proof of Theorem (19.3), inequality (19.3.1), pp. 112–113, for a module admitting a composition series, and Corollary (19.6), pp. 113–114, for the chain conditions. The book uses a commutative ring; the declaration uses left modules over any ring.
- The mathlib Community, *mathlib4*, revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [Submodule.length_lt](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Length.lean#L157 "Submodule.length_lt").

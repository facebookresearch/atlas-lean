# A finite product of Noetherian left modules is Noetherian

Let $R$ be a ring with identity, not necessarily commutative, and let $(M_i)_{i\in I}$ be left $R$-modules indexed by a finite set. If every $M_i$ is Noetherian, then the module $\prod_{i\in I}M_i$ of tuples, with coordinatewise addition and scalar multiplication, is Noetherian over $R$. The index set may be empty.

## Remarks

For a finite index set, [DirectSum.linearEquivFunOnFintype](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/DirectSum/Module.lean#L149 "DirectSum.linearEquivFunOnFintype") identifies the direct sum with the product.

## Sources

- Allen Altman and Steven Kleiman, *A Term of Commutative Algebra*, 1 September 2013, <https://web.mit.edu/18.705/www/13Ed.pdf>, Corollary (16.17), p. 99, for finite direct sums over a commutative ring, in the direction from the summands to the sum.
- The mathlib Community, *mathlib4*, revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [isNoetherian_pi](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Noetherian/Basic.lean#L175 "isNoetherian_pi").

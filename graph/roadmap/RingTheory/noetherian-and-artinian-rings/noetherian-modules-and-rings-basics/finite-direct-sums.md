# A finite direct sum of Noetherian modules is Noetherian

Let $R$ be a commutative ring with identity. Let $(M_i)_{i\in I}$ be a family of Noetherian $R$-modules indexed by a finite set $I$. Then $\bigoplus_{i\in I}M_i$ is Noetherian as an $R$-module. Here the sum consists of tuples with componentwise operations; for $I=\varnothing$ it is the zero module.

## Remarks

The pinned instance is written for a finite product of left modules over a ring. For finite index sets the [direct-sum/product identification](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/DirectSum/Module.lean#L149 "DirectSum.linearEquivFunOnFintype") identifies that module with the direct sum.

## Sources

- Allen Altman and Steven Kleiman, *A Term of Commutative Algebra*, 1 September 2013, <https://web.mit.edu/18.705/www/13Ed.pdf>, Corollary (16.17), p. 99, implication from the summands to their sum.
- The mathlib Community, *mathlib4*, revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [isNoetherian_pi](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Noetherian/Basic.lean#L175 "isNoetherian_pi").

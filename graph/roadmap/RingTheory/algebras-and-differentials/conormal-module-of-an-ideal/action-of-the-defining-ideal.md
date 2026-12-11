# Elements of the defining ideal annihilate the conormal module

For an ideal $I$ of a commutative ring $R$ with identity, consider the action of $R$ on $I/I^2$. If $r\in I$ and $v\in I/I^2$, then $r v=0$. No hypothesis on the square of $I$ in $R$ is needed.

## Sources

- The Stacks Project, *Commutative Algebra*, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [conormal module for a quotient map](https://github.com/stacks/stacks-project/blob/58aa52616ac4dd2abbe09658e4f090f126371076/algebra.tex#L41004-L41023), the conormal module is a module over the quotient ring $R/I$, with its action along the quotient map.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Ideal.Cotangent.smul_eq_zero_of_mem](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/Cotangent.lean#L105 "Ideal.Cotangent.smul_eq_zero_of_mem").

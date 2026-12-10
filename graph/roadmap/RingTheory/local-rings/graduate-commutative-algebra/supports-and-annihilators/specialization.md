# Module support is closed under specialization

Let $M$ be a module over a commutative ring $R$ with identity. Suppose $P$ and $Q$ are prime ideals of $R$ with $P\subseteq Q$. If $M_P\ne0$, then $M_Q\ne0$. In the prime spectrum this says that a specialization of a point in the support still belongs to the support.

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, Exercise (13.33), p. 81, and its solution, p. 208.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Module.mem_support_mono](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Support.lean#L72 "Module.mem_support_mono").

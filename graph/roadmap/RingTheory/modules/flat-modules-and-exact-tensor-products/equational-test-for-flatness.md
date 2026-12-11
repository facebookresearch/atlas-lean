# Flatness is detected by finite linear relations

Let $R$ be a commutative ring with identity and $M$ an $R$-module. Then $M$ is flat over $R$ if and only if, for every $n\geq 0$, every $r_1,\ldots,r_n\in R$ and every $x_1,\ldots,x_n\in M$ with $\sum_i r_i x_i=0$, the relation is trivial. That is, the $x_i$ admit simultaneous expressions $x_i=\sum_j a_{ij}y_j$ with finitely many $y_j\in M$, in which every column of coefficients satisfies $\sum_i r_i a_{ij}=0$ in $R$. No finite generation of $M$ is assumed.

## Sources

- The Stacks Project, *Commutative Algebra*, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Lemma 10.39.11, Tag 00HK](https://stacks.math.columbia.edu/tag/00HK), both directions of the finite-relation test.
- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, Theorem (9.24)(1),(4), p. 58, and Exercise (9.25), pp. 58–59, with its solution on p. 191.
- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Module.Flat.iff_forall_isTrivialRelation](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Flat/EquationalCriterion.lean#L168 "Module.Flat.iff_forall_isTrivialRelation").

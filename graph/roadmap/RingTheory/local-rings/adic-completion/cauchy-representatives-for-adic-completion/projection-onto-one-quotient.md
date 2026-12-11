# Every residue at a fixed level lifts to the adic completion

Let $R$ be a commutative ring with identity, $I$ an ideal of $R$, and $M$ an $R$-module. For each $n\geq0$, the coordinate projection

$$
\widehat M_I\longrightarrow M/I^nM,\qquad (q_j)_{j\ge0}\longmapsto q_n
$$

is surjective. Neither the module $M$ nor the ideal $I$ has to be finitely generated.

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, Example (22.9), p. 133, for the quotient maps in the inverse system, together with the canonical map in (22.1), p. 131, and Proposition (22.8), pp. 132–133. The single-level surjectivity assertion is the pinned declaration.
- The Stacks Project, *Commutative Algebra*, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [§10.96, Tag 00M9](https://stacks.math.columbia.edu/tag/00M9), opening description of completion by compatible residue classes.
- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [AdicCompletion.eval_surjective](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/AdicCompletion/Basic.lean#L395 "AdicCompletion.eval_surjective").

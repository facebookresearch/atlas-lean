# The linear map from adic Cauchy representatives to the completion

Let $R$ be a commutative ring with identity, $I$ an ideal of $R$, and $M$ an $R$-module. On sequences satisfying $x_n-x_m\in I^mM$ for $m\le n$, use termwise addition and scalar multiplication. The map to the $I$-adic completion of $M$ is the $R$-linear map

$$
(x_n)_{n\geq0}\longmapsto (x_n+I^nM)_{n\geq0}\ \in\ \widehat M_I.
$$

At level $n$ the map takes the residue of the term with that same index.

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, proof of Proposition (22.8), p. 133, for the map taking each Cauchy class to its eventual residues. In the pinned map, the source consists of actual sequences with the prescribed precision rather than equivalence classes of ordinary Cauchy sequences.
- The Stacks Project, *Commutative Algebra*, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [§10.96, Tag 00M9](https://stacks.math.columbia.edu/tag/00M9), opening description of completion by compatible residue classes.
- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [AdicCompletion.mk](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/AdicCompletion/Basic.lean#L535 "AdicCompletion.mk").

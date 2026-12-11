# Trivial linear relation in a module

Fix a commutative ring $R$ with identity, an $R$-module $M$, and a finite index set $I$. For coefficients $r_i\in R$ and elements $x_i\in M$, the pair of families $(r_i,x_i)_{i\in I}$ is a **trivial relation** if there are an integer $k\geq 0$, elements $y_1,\ldots,y_k\in M$ and scalars $a_{ij}\in R$ satisfying

$$
x_i=\sum_{j=1}^{k} a_{ij}y_j\quad(i\in I),\qquad
\sum_{i\in I}r_i a_{ij}=0\quad(1\leq j\leq k).
$$

In this formulation the condition is a predicate on the two families; it does not take a separate hypothesis that their scalar product vanishes.

## Sources

- The Stacks Project, *Commutative Algebra*, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Lemma 10.39.11, Tag 00HK](https://stacks.math.columbia.edu/tag/00HK), the definition immediately before the lemma, given there for a relation already known to vanish. The pinned definition uses the two displayed conditions on arbitrary finite families.
- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, Exercise (9.25), formula (9.25.1), pp. 58–59, for the same reconstruction and scalar equations.
- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Module.IsTrivialRelation](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Flat/EquationalCriterion.lean#L74 "Module.IsTrivialRelation").

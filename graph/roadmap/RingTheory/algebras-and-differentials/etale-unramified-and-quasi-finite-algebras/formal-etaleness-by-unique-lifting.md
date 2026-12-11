# Formal étaleness by unique lifting through square-zero ideals

Let $A$ be a commutative algebra over a commutative ring $R$, both with identity. Then $A$ is formally étale over $R$ if and only if the following holds. For each commutative $R$-algebra $B$ and ideal $J\subseteq B$ with $J^2=0$, composition with $B\to B/J$ gives a bijection

$$
\operatorname{Hom}_{R\text{-alg}}(A,B)\longrightarrow\operatorname{Hom}_{R\text{-alg}}(A,B/J).
$$

Thus every map on the right has exactly one lift. No finite presentation hypothesis is part of this criterion.

## Sources

- The Stacks Project, *Commutative Algebra*, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Definition 10.150.1, Tag 00UQ](https://stacks.math.columbia.edu/tag/00UQ), the lifting formulation; the pinned theorem gives it as a criterion for formal étaleness.
- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [Algebra.FormallyEtale.iff_comp_bijective](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Etale/Basic.lean#L83 "Algebra.FormallyEtale.iff_comp_bijective").

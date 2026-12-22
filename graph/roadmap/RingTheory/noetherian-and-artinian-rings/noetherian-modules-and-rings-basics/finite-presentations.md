# Finite generation and finite presentation over a Noetherian ring

Let $R$ be a left Noetherian ring with identity, not necessarily commutative, and let $M$ be a left $R$-module. The existence of a finite generating set for $M$ is equivalent to the existence of a presentation

$$
R^a\longrightarrow R^b\longrightarrow M\longrightarrow 0
$$

that is exact, for some nonnegative integers $a$ and $b$.

## Sources

- Allen Altman and Steven Kleiman, *A Term of Commutative Algebra*, 1 September 2013, <https://web.mit.edu/18.705/www/13Ed.pdf>, Theorem (16.19), conditions (2) and (3), p. 99, for a commutative Noetherian ring; Definition (5.19), p. 27, for the exact-sequence meaning of a finite presentation.
- The Stacks Project, revision 58aa52616ac4dd2abbe09658e4f090f126371076, Algebra, Lemma 10.31.4(1), <https://stacks.math.columbia.edu/tag/00FP>, for the implication from finite generation to finite presentation over a commutative Noetherian ring.
- The mathlib Community, *mathlib4*, revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [Module.finitePresentation_iff_finite](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Module/FinitePresentation.lean#L124 "Module.finitePresentation_iff_finite").

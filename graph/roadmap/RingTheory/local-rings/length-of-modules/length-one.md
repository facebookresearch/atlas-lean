# Simple modules are exactly the modules of length one

Let $R$ be an associative ring with identity and $M$ a left $R$-module. Then $\ell_R(M)=1$ if and only if $M$ is simple: $M\ne0$ and every submodule of $M$ is either $0$ or $M$. The condition uses left submodules even if multiplication in $R$ is not commutative.

## Sources

- The Stacks Project, revision 58aa52616ac4dd2abbe09658e4f090f126371076, Algebra, [Lemma 10.52.10, Tag 00J2](https://stacks.math.columbia.edu/tag/00J2), equivalence of (1) and (2) for a commutative ring; the pinned equivalence is for arbitrary unital rings.
- The mathlib Community, *mathlib4*, revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [Module.length_eq_one_iff](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Length.lean#L275 "Module.length_eq_one_iff").

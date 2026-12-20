# The order at zero is the length of the regular module

For a commutative ring $R$ with identity, let $\operatorname{ord}_R(a)$ be the length of $R/(a)$ as an $R$-module. Then

$$\operatorname{ord}_R(0)=\ell_R(R).$$

The right side is the length of $R$ as its own module, not a prescribed value of infinity.

## Sources

- The Stacks Project, *Algebra*, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Definition 10.52.1, Tag 02LY](https://stacks.math.columbia.edu/tag/02LY), for the meaning of the length on the right.
- The Stacks Project, *Algebra*, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Definition 10.121.2, Tag 02MD](https://stacks.math.columbia.edu/tag/02MD), for the quotient-length convention on nonzero ring elements in its local-domain setting; the value at zero in this article is the pinned ring statement.
- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Ring.ord_zero](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/OrderOfVanishing/Basic.lean#L134 "Ring.ord_zero").

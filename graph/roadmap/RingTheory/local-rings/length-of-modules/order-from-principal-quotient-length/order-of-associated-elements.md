# Associated ring elements have the same order

Let $x,y$ be associated elements of a commutative ring $R$ with identity: $y=xu$ for some unit $u\in R$. Then $\operatorname{ord}_R(x)=\operatorname{ord}_R(y)$, where the order is the length of the principal quotient. No regularity or finite-length hypothesis on $x$ is needed.

## Sources

- The Stacks Project, *Algebra*, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Definition 10.121.2, Tag 02MD](https://stacks.math.columbia.edu/tag/02MD), for the principal-ideal length in the nonzero local-domain case; the pinned comparison for associates holds in any commutative ring.
- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Ring.ord_eq_of_associated](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/OrderOfVanishing/Basic.lean#L160 "Ring.ord_eq_of_associated").

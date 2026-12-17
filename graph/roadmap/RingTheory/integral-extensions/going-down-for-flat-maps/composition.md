# Going down is preserved by composition

Consider unital maps $R\to S\to T$ of commutative rings, with $T$ regarded as an $R$-algebra through their composite. If $S$ has going down over $R$ and $T$ has going down over $S$, then $T$ has going down over $R$. Neither of the two maps is assumed to be an inclusion.

## Sources

- The Stacks Project, *Commutative Algebra*, [Tag 00HX](https://stacks.math.columbia.edu/tag/00HX), revision `58aa52616ac4dd2abbe09658e4f090f126371076`, the composition assertion for going down.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Algebra.HasGoingDown.trans](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/GoingDown.lean#L124 "Algebra.HasGoingDown.trans").

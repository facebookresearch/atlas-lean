# Vector measures, including real and complex measures

Let $(X,\mathcal S)$ be a measurable space and let $V$ be an additive commutative monoid equipped with a topology. A $V$-valued vector measure is a function $\nu:\mathcal P(X)\to V$ with $\nu(\varnothing)=0$ and $\nu(A)=0$ for $A\notin\mathcal S$. For every sequence $(A_j)_{j\ge1}$ of pairwise disjoint measurable sets the sum of the values $\nu(A_j)$ converges unconditionally to $\nu(\bigcup_{j\ge1}A_j)$: the net of sums over finite sets of indices tends to this value.

## Sources

- Sheldon Axler, [*Measure, Integration & Real Analysis*](https://measure.axler.net/), Springer GTM 282 (2020), §9A, definition 9.1, p. 256 (real and complex measures on the σ-algebra).
- The mathlib Community, [`MeasureTheory.VectorMeasure` at the pinned revision](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/VectorMeasure/Defs.lean#L49).

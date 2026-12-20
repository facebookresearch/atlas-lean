# The trace pairing of a commutative algebra

Let $A$ be a commutative algebra over a commutative ring $R$, with identity in both rings. The *trace pairing* is the $R$-bilinear form

$$
B_{A/R}:A\times A\longrightarrow R,\qquad (x,y)\longmapsto\operatorname{Tr}_{A/R}(xy).
$$

Here $\operatorname{Tr}_{A/R}$ is the trace of multiplication on $A$ as an $R$-module, using the zero-trace convention if that module admits no finite basis.

## Sources

- The Stacks Project, revision 58aa52616ac4dd2abbe09658e4f090f126371076, Fields, Definition 9.20.6, for the pairing of a finite field extension; that source does not define the pairing of an arbitrary algebra, <https://stacks.math.columbia.edu/tag/0BIK>.
- The mathlib Community, *mathlib4*, revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [Algebra.traceForm](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Trace/Defs.lean#L169 "Algebra.traceForm"), [Algebra.traceForm_apply](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Trace/Defs.lean#L176 "Algebra.traceForm_apply"), [Algebra.trace_eq_zero_of_not_exists_basis](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Trace/Defs.lean#L79 "Algebra.trace_eq_zero_of_not_exists_basis").

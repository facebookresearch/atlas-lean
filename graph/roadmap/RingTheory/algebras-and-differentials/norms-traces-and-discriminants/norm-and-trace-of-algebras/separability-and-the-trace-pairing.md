# Separability, a nonzero trace and nondegeneracy of the trace pairing

For a finite extension of fields $L/K$, the following conditions are equivalent:

1. $L$ is separable over $K$.
2. Some $a\in L$ has $\operatorname{Tr}_{L/K}(a)\ne 0$.
3. The trace pairing is nondegenerate: if $x\in L$ satisfies $\operatorname{Tr}_{L/K}(xy)=0$ for every $y\in L$, then $x=0$.

## Sources

- The Stacks Project, revision 58aa52616ac4dd2abbe09658e4f090f126371076, Fields, Lemma 9.20.7, <https://stacks.math.columbia.edu/tag/0BIL>.
- The mathlib Community, *mathlib4*, revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [traceForm_nondegenerate_tfae](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Trace/Basic.lean#L504 "traceForm_nondegenerate_tfae").

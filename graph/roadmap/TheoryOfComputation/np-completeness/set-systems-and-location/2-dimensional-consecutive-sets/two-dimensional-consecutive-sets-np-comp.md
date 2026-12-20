# 2-DIMENSIONAL CONSECUTIVE SETS is NP-complete

The 2-DIMENSIONAL CONSECUTIVE SETS decision problem lies in NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Instance: a finite alphabet `Σ` and a collection `C = {Σ₁, Σ₂, ..., Σₙ}` of subsets of `Σ`. Question: is there a partition of `Σ` into disjoint sets `X₁, X₂, ..., X_k` such that each `Xᵢ` has at most one element in common with each `Σⱼ` and such that, for each `Σⱼ ∈ C`, there is an index `l(j)` such that `Σⱼ` is contained in `X_{l(j)} ∪ X_{l(j)+1} ∪ ... ∪ X_{l(j)+|Σⱼ|-1}`?

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [2-DIMENSIONAL CONSECUTIVE SETS belongs to NP](two-dimensional-consecutive-sets-mem-np.md), and [SAT reduces to 2-DIMENSIONAL CONSECUTIVE SETS](sat-dec-poly-many-one-red-two-dimensiona.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [The 2-DIMENSIONAL CONSECUTIVE SETS decision problem](two-dimensional-consecutive-sets-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [2-DIMENSIONAL CONSECUTIVE SETS belongs to NP](two-dimensional-consecutive-sets-mem-np.md)
- [SAT reduces to 2-DIMENSIONAL CONSECUTIVE SETS](sat-dec-poly-many-one-red-two-dimensiona.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/boolean-satisfiability-optimization-and-non-tautology/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [SR19] 2-DIMENSIONAL CONSECUTIVE SETS.
- W. Lipski, Jr., "One more polynomial complete consecutive retrieval problem", Information Processing Letters 6 (1977), 91-93, doi:10.1016/0020-0190(77)90034-5.

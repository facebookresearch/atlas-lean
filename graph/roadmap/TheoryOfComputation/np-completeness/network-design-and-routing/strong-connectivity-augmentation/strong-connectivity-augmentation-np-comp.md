# STRONG CONNECTIVITY AUGMENTATION is NP-complete

The STRONG CONNECTIVITY AUGMENTATION decision problem lies in NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [STRONG CONNECTIVITY AUGMENTATION belongs to NP](strong-connectivity-augmentation-mem-np.md), and [SAT reduces to STRONG CONNECTIVITY AUGMENTATION](sat-dec-poly-many-one-red-strong-connect.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [The STRONG CONNECTIVITY AUGMENTATION decision problem](strong-connectivity-augmentation-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [STRONG CONNECTIVITY AUGMENTATION belongs to NP](strong-connectivity-augmentation-mem-np.md)
- [SAT reduces to STRONG CONNECTIVITY AUGMENTATION](sat-dec-poly-many-one-red-strong-connect.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/boolean-satisfiability-optimization-and-non-tautology/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [ND19] STRONG CONNECTIVITY AUGMENTATION.
- K. P. Eswaran and R. E. Tarjan, "Augmentation problems", SIAM Journal on Computing 5 (1976), 653-665, doi:10.1137/0205044.

# TREE MINOR CONTAINMENT is NP-complete

The TREE MINOR CONTAINMENT decision problem lies in NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Instance: trees `G` and `H`. Question: does `G` contain `H` as a minor?

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [TREE MINOR CONTAINMENT belongs to NP](tree-minor-containment-mem-np.md), and [SAT reduces to TREE MINOR CONTAINMENT](sat-dec-poly-many-one-red-tree-minor-con.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [The TREE MINOR CONTAINMENT decision problem](tree-minor-containment-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [TREE MINOR CONTAINMENT belongs to NP](tree-minor-containment-mem-np.md)
- [SAT reduces to TREE MINOR CONTAINMENT](sat-dec-poly-many-one-red-tree-minor-con.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/boolean-satisfiability-optimization-and-non-tautology/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- J. Matoušek and R. Thomas, "On the complexity of finding iso- and other morphisms for partial k-trees", Discrete Mathematics 108 (1992), 343-364, doi:10.1016/0012-365X(92)90687-B (minor containment is NP-complete even when both graphs are trees of bounded diameter).
- T. Gima, S. Kumabe, K. Kurita, Y. Okada and Y. Otachi, "Dichotomies for tree minor containment with structural parameters", in *WALCOM: Algorithms and Computation*, Lecture Notes in Computer Science 14549, Springer (2024), 392-405, doi:10.1007/978-981-97-0566-5_28 (arXiv:2311.03225, Section 1, records the result of Matoušek and Thomas).
- D. S. Johnson, "The NP-completeness column: an ongoing guide", J. Algorithms 8 (1987), 285-303, doi:10.1016/0196-6774(87)90043-5, Section 1 (MINOR CONTAINMENT "remains NP-complete" when both graphs are trees, citing P. D. Seymour and P. W. Shor, private communications (1987)).

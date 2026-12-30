# COGRAPH EDITING is NP-complete

The COGRAPH EDITING decision problem belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [COGRAPH EDITING belongs to NP](cograph-editing-mem-np.md), and [SAT reduces to COGRAPH EDITING](sat-dec-poly-many-one-red-cograph-editin.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Sources

- Y. Liu, J. Wang, J. Guo and J. Chen, "Complexity and parameterized algorithms for Cograph Editing", Theoretical Computer Science 461 (2012), 45-54, doi:10.1016/j.tcs.2011.11.040.

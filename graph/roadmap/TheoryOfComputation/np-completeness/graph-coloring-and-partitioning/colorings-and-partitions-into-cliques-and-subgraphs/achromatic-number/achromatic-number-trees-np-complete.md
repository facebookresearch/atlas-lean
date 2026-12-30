# ACHROMATIC NUMBER OF TREES is NP-complete

The ACHROMATIC NUMBER OF TREES decision problem belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [ACHROMATIC NUMBER OF TREES belongs to NP](achromatic-number-trees-mem-np.md), and [SAT reduces to ACHROMATIC NUMBER OF TREES](sat-dec-poly-many-one-red-achromatic-num-4.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Sources

- Michael R. Garey and David S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT5] ACHROMATIC NUMBER.
- N. Cairnie and K. Edwards, "Some results on the achromatic number", *Journal of Graph Theory* 26 (1997), 129-136, doi:10.1002/(SICI)1097-0118(199711)26:3<129::AID-JGT3>3.0.CO;2-T.

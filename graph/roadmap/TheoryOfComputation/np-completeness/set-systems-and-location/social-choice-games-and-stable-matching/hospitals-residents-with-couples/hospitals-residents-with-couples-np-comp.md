# HOSPITALS/RESIDENTS WITH COUPLES is NP-complete

The decision problem HOSPITALS/RESIDENTS WITH COUPLES belongs to NP, and every decision problem
in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [HOSPITALS/RESIDENTS WITH COUPLES belongs to NP](hospitals-residents-with-couples-mem-np.md), and [SAT reduces to HOSPITALS/RESIDENTS WITH COUPLES](sat-dec-poly-many-one-red-hospitals-resi.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Sources

- E. Ronn, "NP-complete stable matching problems", Journal of Algorithms 11 (1990), 285-304, doi:10.1016/0196-6774(90)90007-2.
- E. J. McDermid and D. F. Manlove, "Keeping partners together: algorithmic results for the hospitals/residents problem with couples", Journal of Combinatorial Optimization 19 (2010), 279-303, doi:10.1007/s10878-009-9257-2.
- P. Biró, D. F. Manlove, and I. McBride, "The Hospitals / Residents problem with Couples: complexity and integer programming models", Experimental Algorithms (SEA 2014), Lecture Notes in Computer Science 8504, 10-21, doi:10.1007/978-3-319-07959-2_2; extended version arXiv:1308.4534, Section 1.1.1 and Definition 1 (MM-stability), Section 1.2, Theorem 1.

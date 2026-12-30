# TWO-MACHINE MULTI-PURPOSE MACHINE OPEN SHOP, MAXIMUM LATENESS is NP-complete

The decision problem TWO-MACHINE MULTI-PURPOSE MACHINE OPEN SHOP, MAXIMUM LATENESS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [`OMPM2||L_max` belongs to NP](multipurpose-open-shop-two-machines-maxi-4-2.md), and [SAT reduces to `OMPM2||L_max`](sat-dec-poly-many-one-red-multipurpose-o-3.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Sources

- P. Brucker and S. Knust, *Complexity results for scheduling problems*, Universität Osnabrück, class "Shop problems with multipurpose machines" (`OMPM2||L_max`, minimal NP-hard in the strong sense, credited to Lawler, Lenstra, and Rinnooy Kan 1981, 1982).
- E. L. Lawler, J. K. Lenstra, and A. H. G. Rinnooy Kan, "Minimizing maximum lateness in a two-machine open shop", Mathematics of Operations Research 6 (1981), 153-158, doi:10.1287/moor.6.1.153; Erratum, Mathematics of Operations Research 7 (1982), 635, doi:10.1287/moor.7.4.635 (the two-machine open shop, the case `μ_j = {M_j}`).
- P. Brucker, *Scheduling Algorithms*, 5th ed., Springer (2007), Chapter 10 (the MPM open-shop model).

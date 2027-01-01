# TWO-MACHINE UNIT-TIME FLOW SHOP WITH CHAINS, LATE JOBS is NP-complete

The decision problem TWO-MACHINE UNIT-TIME FLOW SHOP WITH CHAINS, LATE JOBS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [FLOW SHOP `F2|p_ij=1;chains|∑ U_i` belongs to NP](unit-flow-shop-chains-late-jobs-mem-np.md), and [SAT reduces to FLOW SHOP `F2|p_ij=1;chains|∑ U_i`](sat-dec-poly-many-one-red-unit-flow-shop.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Sources

- P. Brucker and S. Knust, "Complexity results for single-machine problems with positive finish-start time-lags", Computing 63 (1999), 299-316, doi:10.1007/s006070050036.
- P. Brucker and S. Knust, *Complexity results for scheduling problems*, online classification, class `f_nop` (flow-shop problems without preemption), Universität Osnabrück (last update 2006).

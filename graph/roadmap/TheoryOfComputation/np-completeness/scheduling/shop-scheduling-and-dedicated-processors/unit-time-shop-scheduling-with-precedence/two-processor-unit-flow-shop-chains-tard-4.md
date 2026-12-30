# TWO-PROCESSOR UNIT-TIME FLOW-SHOP TOTAL TARDINESS WITH CHAINS is NP-complete

The decision problem TWO-PROCESSOR UNIT-TIME FLOW-SHOP TOTAL TARDINESS WITH CHAINS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [TWO-PROCESSOR UNIT-TIME FLOW-SHOP TOTAL TARDINESS WITH CHAINS belongs to NP](two-processor-unit-flow-shop-chains-tard-4-2.md), and [SAT reduces to TWO-PROCESSOR UNIT-TIME FLOW-SHOP TOTAL TARDINESS WITH CHAINS](sat-dec-poly-many-one-red-two-processor.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Sources

- P. Brucker and S. Knust, "Complexity results for single-machine problems with positive finish-start time-lags", Computing 63 (1999), 299-316, doi:10.1007/s006070050036 (`F2|pᵢⱼ = 1, chains|∑ Tⱼ` is NP-hard in the strong sense).
- P. Brucker and S. Knust, *Complexity results for scheduling problems*, Universität Osnabrück, table "Flow-shop problems without preemption" (`F2|pᵢⱼ = 1; chains|∑ Tᵢ`, minimal NP-hard, credited to Brucker and Knust 1999).

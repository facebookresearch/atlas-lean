# OPTIMUM INDEX SELECTION is NP-complete

The decision problem [OPTIMUM INDEX SELECTION](optimum-index-selection-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [OPTIMUM INDEX SELECTION belongs to NP](optimum-index-selection-mem-np.md), and [3SAT reduces to OPTIMUM INDEX SELECTION](sat3-dec-poly-many-one-red-optimum-index.md), a reduction in the direction from 3SAT to this problem. Since 3SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Optimum Index Selection Dec](optimum-index-selection-dec.md)
- [NP-complete decision problems](../../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [OPTIMUM INDEX SELECTION belongs to NP](optimum-index-selection-mem-np.md)
- [3SAT reduces to OPTIMUM INDEX SELECTION](sat3-dec-poly-many-one-red-optimum-index.md)
- [3SAT is NP-complete](../../../satisfiability/boolean-satisfiability-optimization-and-non-tautology/3-satisfiability/sat3-dec-np-complete.md)
- [NP-hardness transfers along reductions](../../../satisfiability/boolean-satisfiability-optimization-and-non-tautology/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- D. Comer, "The difficulty of optimum index selection", ACM Transactions on Database Systems 3 (1978), 440-445, doi:10.1145/320289.320296 (read in the report version, Purdue University Computer Sciences Department, CSD-TR 248, September 1977), Section 2 (the Optimum Index Selection Problem, OISP) and Theorem 1 (OISP is NP-complete, by a reduction from 3-SAT that builds a file with attribute values `0` and `1`).

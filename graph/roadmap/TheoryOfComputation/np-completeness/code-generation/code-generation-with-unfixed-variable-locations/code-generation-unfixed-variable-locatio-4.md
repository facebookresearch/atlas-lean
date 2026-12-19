# CODE GENERATION WITH UNFIXED VARIABLE LOCATIONS is NP-complete

The CODE GENERATION WITH UNFIXED VARIABLE LOCATIONS decision problem belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [CODE GENERATION WITH UNFIXED VARIABLE LOCATIONS belongs to NP](code-generation-unfixed-variable-locatio-8.md), and [3SAT reduces to CODE GENERATION WITH UNFIXED VARIABLE LOCATIONS](sat3-dec-poly-many-one-red-code-generati.md), a reduction in the direction from 3SAT to this problem. Since 3SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [CODE GENERATION WITH UNFIXED VARIABLE LOCATIONS as a decision problem](code-generation-unfixed-variable-locatio-3.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [CODE GENERATION WITH UNFIXED VARIABLE LOCATIONS belongs to NP](code-generation-unfixed-variable-locatio-8.md)
- [3SAT reduces to CODE GENERATION WITH UNFIXED VARIABLE LOCATIONS](sat3-dec-poly-many-one-red-code-generati.md)
- [3SAT is NP-complete](../../satisfiability/boolean-satisfiability-optimization-and-non-tautology/3-satisfiability/sat3-dec-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/boolean-satisfiability-optimization-and-non-tautology/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [PO8] CODE GENERATION WITH UNFIXED VARIABLE LOCATIONS (reference [Robertson, 1977]: E. L. Robertson, "Code generation for short/long address machines", technical report, 1977; transformation from 3SAT).
- journal version: E. L. Robertson, "Code generation and storage allocation for machines with span-dependent instructions", ACM Transactions on Programming Languages and Systems 1 (1979), 71-83, doi:10.1145/357062.357067.

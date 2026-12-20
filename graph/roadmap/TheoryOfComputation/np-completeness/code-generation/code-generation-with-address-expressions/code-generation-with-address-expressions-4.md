# CODE GENERATION WITH ADDRESS EXPRESSIONS is NP-complete

The CODE GENERATION WITH ADDRESS EXPRESSIONS decision problem belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [CODE GENERATION WITH ADDRESS EXPRESSIONS belongs to NP](code-generation-with-address-expressions-8.md), and [3SAT reduces to CODE GENERATION WITH ADDRESS EXPRESSIONS](sat3-dec-poly-many-one-red-code-generati.md), a reduction in the direction from 3SAT to this problem. Since 3SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [CODE GENERATION WITH ADDRESS EXPRESSIONS as a decision problem](code-generation-with-address-expressions-3.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [CODE GENERATION WITH ADDRESS EXPRESSIONS belongs to NP](code-generation-with-address-expressions-8.md)
- [3SAT reduces to CODE GENERATION WITH ADDRESS EXPRESSIONS](sat3-dec-poly-many-one-red-code-generati.md)
- [3SAT is NP-complete](../../satisfiability/boolean-satisfiability-optimization-and-non-tautology/3-satisfiability/sat3-dec-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/boolean-satisfiability-optimization-and-non-tautology/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [PO7] CODE GENERATION WITH ADDRESS EXPRESSIONS, pp. 273-274 (reference [Szymanski, 1978]; transformation from 3SAT).
- T. G. Szymanski, "Assembling code for machines with span-dependent instructions", Communications of the ACM 21 (1978), 300-308, doi:10.1145/359460.359474.

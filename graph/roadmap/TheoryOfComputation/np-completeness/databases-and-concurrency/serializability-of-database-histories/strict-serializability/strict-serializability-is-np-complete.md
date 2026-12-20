# STRICT SERIALIZABILITY is NP-complete

The decision problem [STRICT SERIALIZABILITY](strict-serializability-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [STRICT SERIALIZABILITY belongs to NP](strict-serializability-mem-np.md), and [3SAT reduces to STRICT SERIALIZABILITY](sat3-dec-poly-many-one-red-strict-serial.md), a reduction in the direction from 3SAT to this problem. Since 3SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Strict Serializability Dec](strict-serializability-dec.md)
- [NP-complete decision problems](../../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [STRICT SERIALIZABILITY belongs to NP](strict-serializability-mem-np.md)
- [3SAT reduces to STRICT SERIALIZABILITY](sat3-dec-poly-many-one-red-strict-serial.md)
- [3SAT is NP-complete](../../../satisfiability/boolean-satisfiability-optimization-and-non-tautology/3-satisfiability/sat3-dec-np-complete.md)
- [NP-hardness transfers along reductions](../../../satisfiability/boolean-satisfiability-optimization-and-non-tautology/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- D. S. Johnson, "The NP-completeness column: an ongoing guide", Journal of Algorithms 4 (1983), 286-300, doi:10.1016/0196-6774(83)90028-7, problem [4] STRICT SERIALIZABILITY (reference: Sethi; transformation from 3SAT).
- R. Sethi, "Useless actions make a difference: strict serializability of database updates", Journal of the ACM 29 (1982), 394-403, doi:10.1145/322307.322314.

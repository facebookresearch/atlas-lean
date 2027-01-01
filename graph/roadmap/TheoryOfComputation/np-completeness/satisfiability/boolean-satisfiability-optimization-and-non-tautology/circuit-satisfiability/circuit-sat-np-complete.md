# CIRCUIT SAT is NP-complete

The CIRCUIT SAT decision problem on bitstrings belongs to the
class NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [CIRCUIT SAT belongs to NP](circuit-sat-mem-np.md), and [3SAT reduces to CIRCUIT SAT](sat3-dec-poly-many-one-red-circuit-sat.md), a reduction in the direction from 3SAT to this problem. Since 3SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Sources

- Michael R. Garey and David S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness* (1979), CIRCUIT SATISFIABILITY; Stephen A. Cook, "The complexity of theorem-proving procedures" (1971).

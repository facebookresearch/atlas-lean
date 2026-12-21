# SET PACKING is NP-complete

The SET PACKING decision problem lies in NP, and every
decision problem $L$ in NP has a polynomial-time many-one reduction to SET PACKING.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [SET PACKING belongs to NP](set-packing-mem-np.md), and [INDEPENDENT SET reduces to SET PACKING](ind-set-dec-poly-many-one-red-set-packin.md), a reduction in the direction from INDEPENDENT SET to this problem. Since INDEPENDENT SET is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [The SET PACKING decision problem](set-packing-dec.md)
- [NP-complete decision problems](../../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [SET PACKING belongs to NP](set-packing-mem-np.md)
- [INDEPENDENT SET reduces to SET PACKING](ind-set-dec-poly-many-one-red-set-packin.md)
- [INDEPENDENT-SET is NP-complete](../../../graph-covering-and-domination/cliques-independent-sets-and-bicliques/clique-independent-set-and-vertex-cover/part-08/ind-set-dec-np-complete.md)
- [NP-hardness transfers along reductions](../../../satisfiability/boolean-satisfiability-optimization-and-non-tautology/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Michael R. Garey and David S. Johnson, *Computers and Intractability* (1979), SET PACKING; Richard M. Karp, "Reducibility among combinatorial problems" (1972).

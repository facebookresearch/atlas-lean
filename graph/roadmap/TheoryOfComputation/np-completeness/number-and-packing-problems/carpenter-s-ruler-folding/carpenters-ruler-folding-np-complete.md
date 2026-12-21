# CARPENTER'S RULER FOLDING is NP-complete

The CARPENTER'S RULER FOLDING decision problem belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [CARPENTER'S RULER FOLDING belongs to NP](carpenters-ruler-folding-mem-np.md), and [PARTITION reduces to CARPENTER'S RULER FOLDING](partition-dec-poly-many-one-red-carpente.md), a reduction in the direction from PARTITION to this problem. Since PARTITION is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [CARPENTER'S RULER FOLDING as a decision problem](carpenters-ruler-folding-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [CARPENTER'S RULER FOLDING belongs to NP](carpenters-ruler-folding-mem-np.md)
- [PARTITION reduces to CARPENTER'S RULER FOLDING](partition-dec-poly-many-one-red-carpente.md)
- [PARTITION is NP-complete](../partition-subset-sum-and-knapsack-problems/partition-problem/partition-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/boolean-satisfiability-optimization-and-non-tautology/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- J. Hopcroft, D. Joseph and S. Whitesides, "On the movement of robot arms in 2-dimensional bounded regions", SIAM Journal on Computing 14 (1985), 315-333, doi:10.1137/0214025 (conference version: Proc. 23rd Annual Symposium on Foundations of Computer Science (FOCS 1982), 280-289, doi:10.1109/SFCS.1982.29).
- G. Călinescu and A. Dumitrescu, "The carpenter's ruler folding problem", in *Combinatorial and Computational Geometry*, MSRI Publications 52, Cambridge University Press (2005), 155-166 (introduction: the problem "was first posed in [Hopcroft et al. 1985], where the authors proved that the problem is NP-complete using a reduction from the NP-complete problem PARTITION").

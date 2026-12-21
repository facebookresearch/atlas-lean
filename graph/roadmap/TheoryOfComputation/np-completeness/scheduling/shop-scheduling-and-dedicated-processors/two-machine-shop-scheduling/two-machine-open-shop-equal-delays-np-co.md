# TWO-MACHINE OPEN SHOP WITH EQUAL DELAYS is NP-complete

The decision problem TWO-MACHINE OPEN SHOP WITH EQUAL DELAYS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [TWO-MACHINE OPEN SHOP WITH EQUAL DELAYS belongs to NP](two-machine-open-shop-equal-delays-mem-n.md), and [PARTITION reduces to TWO-MACHINE OPEN SHOP WITH EQUAL DELAYS](partition-dec-poly-many-one-red-two-mach.md), a reduction in the direction from PARTITION to this problem. Since PARTITION is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [TWO-MACHINE OPEN SHOP WITH EQUAL DELAYS as a decision problem](two-machine-open-shop-equal-delays-dec.md)
- [NP-complete decision problems](../../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [TWO-MACHINE OPEN SHOP WITH EQUAL DELAYS belongs to NP](two-machine-open-shop-equal-delays-mem-n.md)
- [PARTITION reduces to TWO-MACHINE OPEN SHOP WITH EQUAL DELAYS](partition-dec-poly-many-one-red-two-mach.md)
- [PARTITION is NP-complete](../../../number-and-packing-problems/partition-subset-sum-and-knapsack-problems/partition-problem/partition-np-complete.md)
- [NP-hardness transfers along reductions](../../../satisfiability/boolean-satisfiability-optimization-and-non-tautology/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- W. Yu, *The two-machine flow shop problem with delays and the one-machine total tardiness problem*, PhD thesis, Technische Universiteit Eindhoven (1996), Chapter 2, Appendix "The Open Shop Problem with Equal Delays", Theorem 5 (pp. 17-18).
- P. Brucker and S. Knust, *Complexity results for scheduling problems*, Universität Osnabrück (online tables), class "Open-shop problems with transportation delays" (records the problem `O2|t_ikl = T|Cmax` as minimal NP-hard, citing Yu (1996)).

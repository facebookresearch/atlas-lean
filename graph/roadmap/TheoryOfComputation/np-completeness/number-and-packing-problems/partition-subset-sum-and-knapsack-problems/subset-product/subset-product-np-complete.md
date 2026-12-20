# SUBSET PRODUCT is NP-complete

The decision problem SUBSET PRODUCT lies in NP, and every
decision problem in NP has a polynomial-time many-one reduction to SUBSET PRODUCT.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [SUBSET PRODUCT belongs to NP](subset-product-mem-np.md), and [SUBSET SUM reduces to SUBSET PRODUCT](subset-sum-dec-poly-many-one-red-subset.md), a reduction in the direction from SUBSET SUM to this problem. Since SUBSET SUM is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [SUBSET PRODUCT as a decision problem](subset-product-dec.md)
- [NP-complete decision problems](../../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [SUBSET PRODUCT belongs to NP](subset-product-mem-np.md)
- [SUBSET SUM reduces to SUBSET PRODUCT](subset-sum-dec-poly-many-one-red-subset.md)
- [SUBSET-SUM is NP-complete](../subset-sum/part-06/subset-sum-dec-np-complete.md)
- [NP-hardness transfers along reductions](../../../satisfiability/boolean-satisfiability-optimization-and-non-tautology/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Michael R. Garey and David S. Johnson, *Computers and Intractability* (1979), SUBSET PRODUCT.

# A fraction-field criterion for a finite faithful action with prescribed fixed ring

Let $A\subseteq B$ be domains and write $K=\operatorname{Frac}(A)$ and $L=\operatorname{Frac}(B)$, identified through the compatible maps $A\to K\to L$ and $A\to B\to L$. Let $G$ act by ring automorphisms on $B$ and by field automorphisms on $L$, with the action on $L$ restricting to the given action on $B$. Assume $G$ is finite and $A$ is integrally closed in $K$. Then the following are equivalent:

1. $G$ acts faithfully on $B$ and $B^G=A$.
2. $B$ is integral over $A$, the action of $G$ on $L$ is faithful, and $L^G=K$.

In the second condition, knowing the fixed field is not a substitute for integrality of the upper ring.

## Related results

- [The fixed field of fractions for a finite faithful action](finite-ascent.md)
- [Recovering the fixed ring from an integral extension and its fraction fields](integrally-closed-descent.md)

## Sources

- The Stacks Project, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Tag 09EA](https://stacks.math.columbia.edu/tag/09EA), proof of the lemma, for recovery of the fixed ring when the base is a discrete valuation ring and the upper ring is its integral closure in a finite Galois extension.
- The Stacks Project, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Tag 03B7](https://stacks.math.columbia.edu/tag/03B7), the example of the simultaneous sign change on a polynomial ring in infinitely many variables: the fraction field of its invariant ring is the invariant field. This is an example, not the general assertion.
- The equivalence with integrality on the field side is the result at the Mathlib pin below.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [IsGaloisGroup.iff_isFractionRing](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/IsGaloisGroup/Basic.lean#L107 "IsGaloisGroup.iff_isFractionRing").

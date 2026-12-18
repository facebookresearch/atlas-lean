# Passing a faithful action to fraction fields using integrality

Let $A\subseteq B$ be domains and write $K=\operatorname{Frac}(A)$ and $L=\operatorname{Frac}(B)$, identified through the compatible maps $A\to K\to L$ and $A\to B\to L$. Let $G$ act by ring automorphisms on $B$ and by field automorphisms on $L$, with the action on $L$ restricting to the given action on $B$. Suppose $B$ is integral over $A$, the action on $B$ is faithful and $B^G=A$. Then the action on $L$ is faithful and $L^G=K$. There is no finiteness hypothesis on $G$.

## Related results

- [Faithful action with the prescribed fixed base](fixed-base-action.md)
- [Fixed elements commute with localization](../../not-yet-classified/invariant-localization/is-localization-of-mem-range-iff.md)

## Sources

- The Stacks Project, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Tag 03B7](https://stacks.math.columbia.edu/tag/03B7), the example of the simultaneous sign change on a polynomial ring in infinitely many variables: the fraction field of its invariant ring is the invariant field. This is an example, not the general assertion.
- The general integral-extension statement, without a bound on the size of the acting group, is the result at the Mathlib pin below.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [IsGaloisGroup.to_isFractionRing_of_isIntegral](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/IsGaloisGroup/Basic.lean#L71 "IsGaloisGroup.to_isFractionRing_of_isIntegral").

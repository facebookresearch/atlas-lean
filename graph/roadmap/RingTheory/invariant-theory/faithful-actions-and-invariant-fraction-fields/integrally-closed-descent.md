# Recovering the fixed ring from an integral extension and its fraction fields

Let $A\subseteq B$ be domains and write $K=\operatorname{Frac}(A)$ and $L=\operatorname{Frac}(B)$, identified through the compatible maps $A\to K\to L$ and $A\to B\to L$. Let $G$ act by ring automorphisms on $B$ and by field automorphisms on $L$, with the action on $L$ restricting to the given action on $B$. Suppose $A$ is integrally closed in $K$ and $B$ is integral over $A$. If $G$ acts faithfully on $L$ and $L^G=K$, then $G$ acts faithfully on $B$ and $B^G=A$. No assumption that $G$ is finite or that $B$ is integrally closed is made.

## Related results

- [Faithful action with the prescribed fixed base](fixed-base-action.md)
- [Passing a faithful action to fraction fields using integrality](integral-ascent.md)

## Sources

- The Stacks Project, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Tag 09EA](https://stacks.math.columbia.edu/tag/09EA), proof of the lemma, for recovery of the fixed ring when the base is a discrete valuation ring and the upper ring is its integral closure in a finite Galois extension.
- The pinned theorem uses a compatible action on an integral extension, not necessarily the whole integral closure, and does not require a finite group.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [IsGaloisGroup.of_isFractionRing](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/IsGaloisGroup/Basic.lean#L88 "IsGaloisGroup.of_isFractionRing").

# The prime-field Witt ring is the ring of p-adic integers

For every prime $p$, the ring of infinite $p$-typical Witt vectors over $\mathbb F_p$ is isomorphic to the ring of $p$-adic integers:

$$W(\mathbb F_p)\;\xrightarrow{\ \sim\ }\;\mathbb Z_p.$$

The forward map assigns to a Witt vector the $p$-adic integer specified by its compatible residues modulo all $p^n$. In the reverse direction, reduce a $p$-adic integer modulo each $p^n$ and use the finite ring isomorphisms to obtain its compatible Witt truncations. The coefficient field here is $\mathbb F_p$ itself, not an arbitrary finite field of characteristic $p$.

## Related results

- Compatible maps into the finite Witt rings determine a unique map: [WittVector.lift](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/WittVector/Truncated.lean#L436 "WittVector.lift") and [WittVector.lift_unique](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/WittVector/Truncated.lean#L457 "WittVector.lift_unique") in Mathlib.

## Sources

- Johan Commelin and Robert Y. Lewis, [*Formalizing the Ring of Witt Vectors*](https://arxiv.org/pdf/2010.02595v2), arXiv:2010.02595v2, §2.4, p. 4, for the comparison, and §6.2, p. 12, for the two inverse maps.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [WittVector.equiv](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/WittVector/Compare.lean#L199 "WittVector.equiv").

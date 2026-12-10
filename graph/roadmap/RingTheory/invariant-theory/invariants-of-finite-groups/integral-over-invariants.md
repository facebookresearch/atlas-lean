# A ring is integral over the fixed subring of a finite group

Suppose a finite group $G$ acts on a commutative ring $A$ with identity by ring automorphisms. Then the inclusion $A^G\subseteq A$ is integral: given $a\in A$, there is a monic polynomial with coefficients in $A^G$ having $a$ as a root.

## Remarks

In the [integrality theorem](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Invariant/Basic.lean#L142 "Algebra.IsInvariant.isIntegral"), the base may be any commutative ring $B$ equipped with a unital map to $A$ whose image contains every $G$-fixed element. This is the [invariant-extension hypothesis](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Invariant/Defs.lean#L34 "Algebra.IsInvariant"); taking $B=A^G$ gives the inclusion above.

## Sources

- The Stacks Project, revision 58aa526, More on Algebra, Lemma 15.112.8, <https://stacks.math.columbia.edu/tag/0BRI>, first sentence of the proof.
- Allen Altman and Steven Kleiman, *A Term of Commutative Algebra*, 1 September 2013, <https://web.mit.edu/18.705/www/13Ed.pdf>, Exercise (10.22), p. 63, and solution pp. 193–194 (for a finite group of automorphisms).

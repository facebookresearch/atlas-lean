# Surjective ring homomorphisms are integral

Let $f:R\to S$ be a surjective unital homomorphism of commutative rings with identity. Then $f$ is integral: for every $s\in S$ there is a monic polynomial over $R$ that vanishes at $s$ when its coefficients are mapped to $S$ by $f$. Neither ring is required to be nonzero.

## Sources

- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [RingHom.isIntegral_of_surjective](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/IntegralClosure/IsIntegralClosure/Basic.lean#L574-L575) and the [definitions of integrality for a ring map and an element](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/IntegralClosure/IsIntegral/Defs.lean#L37-L46).

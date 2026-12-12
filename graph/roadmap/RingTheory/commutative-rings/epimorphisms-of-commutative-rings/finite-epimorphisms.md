# A commutative ring map is surjective exactly when it is finite and epic

Let $f:R\to S$ be a unital homomorphism of commutative rings. Then $f$ is surjective if and only if both of the following hold:

- $f$ is an epimorphism in the category of commutative rings with identity;
- $S$ is a finitely generated $R$-module for the action induced by $f$.

Finiteness here concerns generators as a module, not generators as an algebra.

## Sources

- The Stacks Project, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Tag 04VT](https://stacks.math.columbia.edu/tag/04VT), Lemma 10.107.6, both directions.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [RingHom.surjective_iff_epi_and_finite](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Category/Ring/Epi.lean#L49 "RingHom.surjective_iff_epi_and_finite").

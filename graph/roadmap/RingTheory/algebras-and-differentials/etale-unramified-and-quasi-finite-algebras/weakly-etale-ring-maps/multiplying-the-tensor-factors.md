# The multiplication homomorphism from a tensor square

Let $A$ be a commutative semiring with identity and let $B$ be a commutative unital $A$-algebra. Multiplication in $B$ gives the $A$-algebra homomorphism

$$\mu_{B/A}:B\otimes_A B\longrightarrow B,\qquad b\otimes b'\longmapsto bb'.$$

Here both the tensor square and the target are regarded as algebras over $A$.

## Sources

- A. Altman and S. Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, (8.22), p. 53, for the algebra map from a tensor product induced by two algebra maps, here taking both to be identities. This source uses commutative rings; the pinned construction also allows commutative semirings.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Algebra.TensorProduct.lmul'](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/TensorProduct/Maps.lean#L762 "Algebra.TensorProduct.lmul'").

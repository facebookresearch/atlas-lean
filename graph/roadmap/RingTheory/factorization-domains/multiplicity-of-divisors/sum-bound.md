# A lower bound for the multiplicity of a sum

Let $R$ be a unital semiring. For arbitrary $p,a,b\in R$, write $v_p(x)$ for the extended multiplicity computed from factorizations $x=p^k c$. Then

$$\min\{v_p(a),v_p(b)\}\leq v_p(a+b).$$

No primality of $p$, additive inverses, or commutativity of multiplication is required. The inequality is between extended natural numbers.

## Sources

- Victor Shoup, [*A Computational Introduction to Number Theory and Algebra*](https://shoup.net/ntb/ntb-v2.pdf), version 2 (2008), §1.3, Exercise 1.29, p. 13, for the additive inequality on integers with a prime divisor. The pinned result is for an arbitrary divisor in a semiring.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [min_le_emultiplicity_add](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Multiplicity.lean#L585 "min_le_emultiplicity_add").

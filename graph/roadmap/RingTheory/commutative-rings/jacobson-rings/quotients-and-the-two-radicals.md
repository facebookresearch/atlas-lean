# The nilradical and Jacobson radical test on quotient rings

Let $R$ be a commutative ring with identity. For a commutative ring $B$ with identity, write $\operatorname{Nil}(B)$ for its ideal of nilpotent elements and $J(B)$ for the intersection of its maximal ideals. The ring $R$ is Jacobson if and only if

$$
\operatorname{Nil}(R/I)=J(R/I)\quad\text{for every ideal } I\subseteq R.
$$

In particular, $\operatorname{Nil}(R)=J(R)$ when $R$ is Jacobson.

## Remarks

For an individual ideal, the pinned [quotient comparison](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Jacobson/Ideal.lean#L330 "Ideal.radical_eq_jacobson_iff_radical_quotient_eq_ringJacobson") relates equality of its two radicals to equality of the radicals in its quotient. The statement above tests all quotients of one ring.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Ideal of a ring](../ideals-and-ideal-operations/ideal.md)
- [Quotient ring of a commutative ring by an ideal](../ideals-and-ideal-operations/quotient-ring.md)
- [Radical of an ideal](../ideals-and-ideal-operations/products-and-powers-of-ideals/radical-of-ideal.md)
- [Units characterization of the Jacobson radical of a commutative ring](../ideals-and-ideal-operations/jacobson-radical-unit-characterization.md)
- [Jacobson ring](jacobson-ring.md)

## Proof depends on

- [Quotients of Jacobson rings are Jacobson](quotients-of-jacobson-rings.md)
- [Quotient ring of a commutative ring by an ideal](../ideals-and-ideal-operations/quotient-ring.md)

## Sources

- Allen Altman and Steven Kleiman, *A Term of Commutative Algebra*, 1 September 2013, <https://web.mit.edu/18.705/www/13Ed.pdf>, (15.20), p. 93, immediately after (15.20.1); (3.1), p. 11 and (3.22), p. 14, for the two radicals.

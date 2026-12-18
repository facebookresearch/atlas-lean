# Perturbing a module isomorphism by a map into a radical multiple

Let $R$ be a commutative ring with identity and $I$ an ideal contained in its Jacobson radical. Let $M$ and $N$ be finitely generated $R$-modules. Suppose $\alpha:M\to N$ is an $R$-linear isomorphism and $\beta:M\to N$ is an $R$-linear map with image in $IN$, the submodule of finite sums of products $ay$ with $a\in I$ and $y\in N$.

Then $\alpha+\beta:M\to N$, given by $x\mapsto\alpha(x)+\beta(x)$, is an $R$-linear isomorphism. Neither freeness of the modules nor locality of the ring is required.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Ideal of a ring](../../commutative-rings/ideals-and-ideal-operations/ideal.md)
- [Jacobson radical of a commutative ring](../../commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/jacobson-radical.md)
- [Finitely generated module](../finitely-generated-module.md)
- [Linear map](../../../Algebra/modules/linear-map.md)
- [Range of a linear map as a subspace of its target](../../../Algebra/modules/range-linear-map.md), for the image of the perturbing map.

## Proof depends on

- [Quotient module](../../../Algebra/modules/quotient-module.md), for reduction of the target modulo $IN$.
- [Nakayama's lemma for maps onto a finite module](../../local-rings/nakayama-surjectivity-criterion.md), applied to the sum, since its reduction agrees with that of the surjective map $\alpha$.
- [Units characterization of the Jacobson radical of a commutative ring](../../commutative-rings/ideals-and-ideal-operations/jacobson-radical-unit-characterization.md), for the fact that a scalar congruent to one modulo $I$ is a unit in the cokernel argument.
- [A surjective endomorphism of a finite module is invertible](surjective-endomorphism.md), applied after composing the sum on the left with $\alpha^{-1}$.

## Related results

- [An annihilator criterion for equality with an ideal multiple](../../local-rings/adic-and-derived-completion/adic-completion/artin-rees-and-krull-intersection/annihilator-criterion.md), the annihilator criterion used on the cokernel in the surjectivity step.

## Sources

- The perturbation result is posed as an exercise in Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013 version, Exercise (10.15), p. 62; solution p. 193. For the proof inputs see Proposition (10.3), p. 60, Corollary (10.4), p. 61, and Proposition (10.13), p. 62.

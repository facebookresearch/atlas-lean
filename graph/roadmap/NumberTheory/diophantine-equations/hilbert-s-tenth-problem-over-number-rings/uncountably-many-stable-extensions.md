# Uncountably many stable extensions with prescribed splitting

Fix a number field $K$ with algebraic closure $\overline K$ and a finite set $\Sigma$ of places of $K$. Let $V$ satisfy one of the following hypotheses:

- $V$ is a simple abelian variety over $K$, and every endomorphism of $V$ over $\overline K$ is defined over $K$.
- $V$ is an irreducible curve over $K$. Its normalized completion $C$ has genus at least one, and every endomorphism of the Jacobian of $C$ over $\overline K$ is defined over $K$.

Here simplicity excludes nonzero proper abelian subvarieties over $K$, and endomorphisms are homomorphisms of abelian varieties.

There are uncountably many pairwise non-isomorphic extensions $K\subseteq L\subseteq\overline K$ for which $V$ is Diophantine stable, so $V(L)=V(K)$, and every $v\in\Sigma$ splits completely in $L$. For this algebraic extension complete splitting is required in every finite intermediate extension of $K$.

## Depends on

- [Diophantine stability of a variety](diophantine-stability-of-a-variety.md)
- [Integral closure of ℤ in a field and the ring of integers of a number field](../../algebraic-number-theory/number-fields-embeddings/ring-of-integers.md)
- [Every field has an algebraic closure](../../../FieldTheory/extensions-and-closure/algebraic-closures/algebraic-closure-existence.md)
- [Places of a number field](../../algebraic-number-theory/adeles-class-field-theory/places-of-a-number-field/place.md)
- [Abelian scheme](../../../AlgebraicGeometry/abelian-varieties/abelian-schemes/abelian-scheme.md)
- [Genus of a smooth proper curve](../../../AlgebraicGeometry/algebraic-curves/jacobians-and-compactified-jacobians/jacobians-of-curves/genus.md)
- [Jacobian of a smooth proper curve](../../../AlgebraicGeometry/algebraic-curves/jacobians-and-compactified-jacobians/jacobians-of-curves/jacobian.md)

## Proof depends on

- [Diophantine stability primes for simple abelian varieties](diophantine-stability-primes-for-simple-abelian-varieties.md)
- [Diophantine stability primes for curves](diophantine-stability-primes-for-curves.md)
- [Finitely many algebraic elements generate a finite extension](../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/finitely-generated-algebraic-extension-is-finite.md)
- [Degree of a field extension](../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/degree-of-a-field-extension.md)
- [Four equivalent characterizations of finite Galois extensions](../../../FieldTheory/galois-theory/finite-galois-extensions/galois-extension-characterization.md)
- [Cyclic group](../../../GroupTheory/group-basics/cyclic-groups/cyclic-group.md)

## Expansion

At each finite stage use the positive-density stability theorem for the given variety, with the places above $\Sigma$ and a prime larger than the preceding ones. Check the endomorphism hypotheses after base change. Separate descent of points to a finite stage, splitting at all places above $\Sigma$ and recovery of the exponent sequence from the degrees of finite subextensions.

## Sources

- B. Mazur and K. Rubin, with an appendix by M. Larsen, [*Diophantine stability*](https://doi.org/10.1353/ajm.2018.0014), Amer. J. Math. 140 (2018), 517–616, [arXiv:1503.04642v3](https://arxiv.org/pdf/1503.04642v3#page=9), §4, Theorem 4.1 and proof, p. 9; §1.A, Theorems 1.2 and 1.3, p. 2, for the two hypotheses.

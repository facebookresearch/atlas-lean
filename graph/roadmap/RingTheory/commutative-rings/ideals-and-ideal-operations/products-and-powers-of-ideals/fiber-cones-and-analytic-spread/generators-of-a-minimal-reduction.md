# Generators of a minimal reduction extend to intermediate ideals

Let $(R,\mathfrak m)$ be a commutative Noetherian local ring with residue
field $k=R/\mathfrak m$. Let $I$ be an ideal of $R$ and $J$ a minimal
reduction of $I$.

1. The two ideals satisfy $J\cap\mathfrak m I=\mathfrak m J$.
2. For each ideal $K$ with $J\subseteq K\subseteq I$ and each minimal
   generating set $S$ of $J$, there is a minimal generating set of $K$
   containing $S$.

Unpacking the definitions, minimality of the reduction excludes a proper
subideal of $J$ that reduces $I$. Minimality of a generating set excludes a
proper subset that still generates the same ideal.

## Remarks

The source's claims beyond the statement above.

- Write $L=J\cap\mathfrak m I$ and $t=\dim_k(J/L)$. There are generators
  $x_1,\ldots,x_t$ of $J$ whose classes form a basis of $J/L$, and no
  fewer than $t$ elements generate $J$ (Swanson and Huneke, proof of
  Proposition 8.3.3(1), p. 163).
- For every $K$ in (2), $J\cap\mathfrak m K=\mathfrak m J$ (Swanson and
  Huneke, proof of Proposition 8.3.3(2), p. 163).

## Depends on

- [Noetherian ring](../../../../noetherian-and-artinian-rings/noetherian-ring.md)
- [Local ring](../../../../local-rings/local-rings-and-residue-fields/local-ring.md)
- [Residue field of a local ring](../../../../local-rings/local-rings-and-residue-fields/residue-field-local-ring.md)
- [Ideal of a ring](../../ideal.md)
- [Sum, intersection and product of two ideals](../../operations-on-ideals/sum-intersection-product-of-ideals.md)
- [Reduction of an ideal](../../../../integral-extensions/integral-closure-and-reductions-of-ideals/reduction.md)
- [Minimal reductions and basic ideals](minimal-reduction.md)
- [Finitely generated module](../../../../modules/finitely-generated-module.md)

## Proof depends on

- [The ascending chain condition and finite generation](../../../../noetherian-and-artinian-rings/noetherian-acc.md)
- [Quotient module](../../../../../Algebra/modules/quotient-module.md)
- [Finite-dimensional vector space](../../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)
- [Every vector space has a basis](../../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/existence-of-bases/exists-basis.md)
- [The Jacobson radical of a local ring is its maximal ideal](../../../../local-rings/local-rings-and-residue-fields/jacobson-radical-of-a-local-ring.md)
- [A Jacobson radical criterion for changing a reduction](reduction-modulo-a-subideal.md), with $L=J\cap\mathfrak m I$ and $J'=(x_1,\ldots,x_t)$.
- [A linearly independent family is no larger than a finite spanning set](../../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/linear-independent-le-span.md)
- [The minimum number of generators over a local ring](../../../../modules/nakayama-and-finite-modules/generator-number.md)
- [Extending a linearly independent set within a larger set](../../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/existence-of-bases/exists-linear-indep-on-extension.md), in $K/\mathfrak m K$.
- [Lifting generators from the residue vector space](../../../../modules/nakayama-and-finite-modules/lifting-generators.md)

## Sources

- I. Swanson and C. Huneke, [*Integral Closure of Ideals, Rings, and Modules*](https://www.math.purdue.edu/~iswanso/book/SwansonHuneke.pdf), London Mathematical Society Lecture Note Series 336, author PDF of 5 July 2024, §8.3, Definition 8.3.1, p. 162, and Proposition 8.3.3(1)–(2) and its proof, p. 163.

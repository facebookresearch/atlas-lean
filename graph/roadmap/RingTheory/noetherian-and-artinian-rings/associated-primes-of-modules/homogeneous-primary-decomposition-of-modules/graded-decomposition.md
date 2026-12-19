# Homogeneous components in primary decomposition and homogeneous associated primes

Let $R$ be a Noetherian commutative ring with identity graded by the nonnegative integers. Give a finitely generated $R$-module $M$ a compatible integer grading, and let $N$ be a homogeneous submodule: if an element belongs to $N$, each of its homogeneous components belongs to $N$. Then:

1. Every associated prime of $M/N$ is a homogeneous ideal of $R$. Thus if a prime is the annihilator of a nonzero class in $M/N$, it contains the homogeneous components of each of its elements.
2. One can write $N=\bigcap_{i=1}^r Q_i$ with each $Q_i$ both primary and homogeneous, and with the decomposition irredundant.

Primary means that $M/Q_i$ has a single associated prime. Irredundancy means that these component primes are distinct and no component can be removed without changing the intersection. The empty intersection is $M$ when $N=M$. The existence assertion concerns a choice of components; it does not say that every primary decomposition uses homogeneous ones.

## Depends on

- [Noetherian ring](../../noetherian-ring.md)
- [Finitely generated module](../../../modules/finitely-generated-module.md)
- [Graded Module Cat](../../../../Algebra/graded-structures/integer-graded-modules-and-degree-zero-homogeneo/graded-module-cat.md), for the compatible module grading over a nonnegatively graded ring.
- [Submodule](../../../../Algebra/modules/submodule.md)
- [Quotient module](../../../../Algebra/modules/quotient-module.md)
- [Lasker–Noether theorem: primary decomposition in a Noetherian module](../../lasker-noether-theorem.md), for the primary-submodule criterion in its statement.
- [Over a Noetherian ring, the annihilator of a nonzero element lies in an associated prime](../associated-primes-nonempty.md), for the element-annihilator convention for associated primes over a Noetherian ring.
- [Minimal primary decompositions of ideals](../../primary-decomposition/minimal-decomposition.md), for the submodule convention for an irredundant decomposition in the remarks.

## Proof depends on

- [Finitely generated modules over a Noetherian ring are Noetherian](../../finitely-generated-module-noetherian.md), so the finite module is Noetherian.
- [Lasker–Noether theorem: primary decomposition in a Noetherian module](../../lasker-noether-theorem.md), for the underlying finite primary decomposition without grading.
- [The homogeneous part of a primary submodule is primary](primary-core.md), to keep the components primary when passing to their homogeneous parts.
- [Minimal primary decompositions of ideals](../../primary-decomposition/minimal-decomposition.md), for the submodule irredundancy conditions recorded in the remarks.
- [First uniqueness theorem for primary decomposition](../../primary-decomposition/first-uniqueness.md), for the submodule form identifying the component radicals with the associated primes of the quotient.
- [Radical of an ideal](../../../commutative-rings/products-and-powers-of-ideals/radical-of-ideal.md), for the radical of the annihilator of a graded quotient.

## Expansion

Start with an irredundant ungraded primary decomposition as in (18.21); the ungraded existence statement linked above does not by itself assert irredundancy. The proof of (20.27) uses that the homogeneous parts of the chosen components still intersect in $N$, and the component-count criterion of (18.19) for irredundancy. For the associated primes, supply the induced grading on a quotient by a homogeneous submodule (20.21) and the homogeneity of its annihilator and of the radical of that annihilator (20.25). A decomposition theorem for ideals alone does not supply these module inputs.

## Related results

- [Homogeneous submodules in a compatibly graded semimodule](https://github.com/facebookresearch/atlas-lean/blob/eb6df8d2bbb7bbbc22fea9192be0a94b6ecb003d/graph/roadmap/Algebra/graded-structures/homogeneous-submodules-and-subsemirings/graded-submodule-data.md), for componentwise closure of a submodule.
- [The radical of a homogeneous ideal is homogeneous](https://github.com/facebookresearch/atlas-lean/blob/756084124bba2c6a555d837046908f321601849d/graph/roadmap/RingTheory/commutative-rings/homogeneous-ideals-and-their-radicals/radical-preserves-homogeneity.md), for the radical step after the annihilator has been shown homogeneous.

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), version of 1 September 2013, Theorem (20.27) and its proof, p. 123. The two clauses above are its assertions about associated primes and the existence of a homogeneous irredundant decomposition. See (18.13), p. 107, for irredundancy.

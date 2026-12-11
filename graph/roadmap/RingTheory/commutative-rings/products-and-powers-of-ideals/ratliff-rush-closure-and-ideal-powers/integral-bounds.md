# Integral closure bounds the Ratliff–Rush closure

Let $I$ be an ideal containing a non-zero-divisor in a commutative Noetherian ring with identity. Write $\overline I$ for the integral closure of $I$ as an ideal in that ring. Then

$$ I\subseteq\widetilde I\subseteq\overline I\subseteq\sqrt I.$$

In particular, a regular ideal that is integrally closed, or that is radical, is Ratliff–Rush closed.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Ideal of a ring](../../ideal.md)
- [Noetherian ring](../../../noetherian-and-artinian-rings/noetherian-ring.md)
- [Non-zero-divisor](../../../../GroupTheory/group-rings/ore-condition-for-group-algebras/is-non-zero-divisor.md)
- [Ratliff–Rush closure of an ideal](closure.md)
- [Radical of an ideal](../radical-of-ideal.md)

## Proof depends on

- [Ratliff–Rush closure of an ideal](closure.md)
- [Finitely generated module](../../../modules/finitely-generated-module.md)
- [Radical of an ideal](../radical-of-ideal.md)

## Expansion

The proof requires the determinant trick on a power of the regular ideal and the description of elements integral over an ideal.

## Related results

- [Integral dependence over an ideal](https://github.com/facebookresearch/atlas-lean/blob/0ae85f3c9fbc44418f421f9e20146f62b0e223cb/graph/roadmap/RingTheory/integral-extensions/integral-closure-and-reductions-of-ideals/integral-over-an-ideal.md)
- [The integral closure of an ideal is an integrally closed ideal](https://github.com/facebookresearch/atlas-lean/blob/0ae85f3c9fbc44418f421f9e20146f62b0e223cb/graph/roadmap/RingTheory/integral-extensions/integral-closure-and-reductions-of-ideals/closed-ideal.md)
- [A finite-module test for integral dependence over an ideal](https://github.com/facebookresearch/atlas-lean/blob/0ae85f3c9fbc44418f421f9e20146f62b0e223cb/graph/roadmap/RingTheory/integral-extensions/integral-closure-and-reductions-of-ideals/module-test.md)

## Sources

- Maria Evelina Rossi and Irena Swanson, [*Notes on the behavior of the Ratliff-Rush filtration*](https://arxiv.org/pdf/math/0209308v1), arXiv:math/0209308v1 (2002), introduction, p. 2, inclusion chain and the two classes of closed regular ideals.
- Tony J. Puthenpurakal and Fahed Zulfeqarr, [*Ratliff-Rush filtrations associated with ideals and modules in a Noetherian ring*](https://arxiv.org/pdf/math/0608498v1), arXiv:math/0608498v1 (2006), §4, Remark 4.1 and Proposition 4.2, p. 10, for the determinant argument with module $R$.

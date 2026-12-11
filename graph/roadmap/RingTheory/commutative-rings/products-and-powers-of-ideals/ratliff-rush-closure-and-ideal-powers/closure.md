# Ratliff–Rush closure of an ideal

For an ideal $I$ of a commutative Noetherian ring $R$ with identity, its **Ratliff–Rush closure** in the colon-union convention is

$$\widetilde I=\bigcup_{k\geq 1}(I^{k+1}:I^k).$$

The terms use ordinary ideal powers and ideal quotients in $R$. An ideal is **Ratliff–Rush closed** when it equals $\widetilde I$. A *regular ideal* means an ideal containing a non-zero-divisor of $R$.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Ideal of a ring](../../ideal.md)
- [Noetherian ring](../../../noetherian-and-artinian-rings/noetherian-ring.md)
- [Non-zero-divisor](../../../../GroupTheory/group-rings/ore-condition-for-group-algebras/is-non-zero-divisor.md)

## Proof depends on

None; this is a definition.

## Expansion

The local prerequisites still needed are ordinary ideal powers and the ideal quotient of two ideals.

## Related results

- [Sum, intersection and product of two ideals](https://github.com/facebookresearch/atlas-lean/blob/663630daf529d73a9d8a8100d07ef7235c8b87e4/graph/roadmap/RingTheory/commutative-rings/operations-on-ideals/sum-intersection-product-of-ideals.md)
- [Colon of two ideals](https://github.com/facebookresearch/atlas-lean/blob/663630daf529d73a9d8a8100d07ef7235c8b87e4/graph/roadmap/RingTheory/commutative-rings/operations-on-ideals/colon-ideal.md)
- [Testing a generating set suffices for the colon of a submodule](https://github.com/facebookresearch/atlas-lean/blob/5cc786c2cc48044a212cc87facbf4d3a18242608/graph/roadmap/RingTheory/commutative-rings/colon-ideals-and-ideal-quotients/testing-a-generating-set.md)

## Sources

- Maria Evelina Rossi and Irena Swanson, [*Notes on the behavior of the Ratliff-Rush filtration*](https://arxiv.org/pdf/math/0209308v1), arXiv:math/0209308v1 (2002), introduction, p. 1, the associated ideal and closedness for regular ideals.
- Tony J. Puthenpurakal and Fahed Zulfeqarr, [*Ratliff-Rush filtrations associated with ideals and modules in a Noetherian ring*](https://arxiv.org/pdf/math/0608498v1), arXiv:math/0608498v1 (2006), introduction, p. 1, and §1, Remarks 1.1(a)–(b), p. 3, for the colon-union definition for any ideal, taking the module to be the ring.

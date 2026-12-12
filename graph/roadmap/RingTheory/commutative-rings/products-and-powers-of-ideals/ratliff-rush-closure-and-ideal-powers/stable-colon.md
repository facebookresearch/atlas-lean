# The colons of successive ordinary powers stabilize

Let $I$ be an ideal in a commutative Noetherian ring $R$ with identity. Set $C_k=(I^{k+1}:I^k)$ for $k\geq0$, using $I^0=R$. The ideals $C_k$ form an ascending chain beginning with $C_0=I$. There exists $N$ such that $C_k=\widetilde I$ for every $k\geq N$. No non-zero-divisor in $I$ is required for stabilization of this chain.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Ideal of a ring](../../ideal.md)
- [Noetherian ring](../../../noetherian-and-artinian-rings/noetherian-ring.md)
- [Ratliff–Rush closure of an ideal](closure.md)

## Proof depends on

- [Noetherian ring](../../../noetherian-and-artinian-rings/noetherian-ring.md)
- [Ratliff–Rush closure of an ideal](closure.md)

## Expansion

The proof needs the multiplication rule for consecutive powers and the ideal-quotient membership test.

## Related results

- [Sum, intersection and product of two ideals](https://github.com/facebookresearch/atlas-lean/blob/663630daf529d73a9d8a8100d07ef7235c8b87e4/graph/roadmap/RingTheory/commutative-rings/operations-on-ideals/sum-intersection-product-of-ideals.md)
- [Colon of two ideals](https://github.com/facebookresearch/atlas-lean/blob/663630daf529d73a9d8a8100d07ef7235c8b87e4/graph/roadmap/RingTheory/commutative-rings/operations-on-ideals/colon-ideal.md)
- [Testing a generating set suffices for the colon of a submodule](https://github.com/facebookresearch/atlas-lean/blob/5cc786c2cc48044a212cc87facbf4d3a18242608/graph/roadmap/RingTheory/commutative-rings/colon-ideals-and-ideal-quotients/testing-a-generating-set.md)

## Sources

- Maria Evelina Rossi and Irena Swanson, [*Notes on the behavior of the Ratliff-Rush filtration*](https://arxiv.org/pdf/math/0209308v1), arXiv:math/0209308v1 (2002), introduction, p. 2, paragraph on stabilization of the union, in the regular-ideal setting.
- Tony J. Puthenpurakal and Fahed Zulfeqarr, [*Ratliff-Rush filtrations associated with ideals and modules in a Noetherian ring*](https://arxiv.org/pdf/math/0608498v1), arXiv:math/0608498v1 (2006), §1, ascending chain and Remarks 1.1(a)–(b), p. 3, specialized to the module $R$.

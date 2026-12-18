# The colons of successive ordinary powers stabilize

Let $I$ be an ideal in a commutative Noetherian ring $R$ with identity. Set $C_k=(I^{k+1}:I^k)$ for $k\geq0$, using $I^0=R$. The ideals $C_k$ form an ascending chain beginning with $C_0=I$. There exists $N$ such that $C_k=\widetilde I$ for every $k\geq N$. No non-zero-divisor in $I$ is required for stabilization of this chain.

## Depends on

- [Colon of two ideals](../../operations-on-ideals/colon-ideal.md)
- [Sum, intersection and product of two ideals](../../operations-on-ideals/sum-intersection-product-of-ideals.md)
- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Ideal of a ring](../../ideal.md)
- [Noetherian ring](../../../noetherian-and-artinian-rings/noetherian-ring.md)
- [Ratliff–Rush closure as a union of colons](colon-union.md)
- [Colons of consecutive ideal powers](successive-power-colons.md)

## Proof depends on

- [Ordinary powers by submodule multiplication](ordinary-powers-by-submodule-multiplication.md)
- [The unit ideal is the whole semiring](one-as-an-ideal.md)
- [Sum, intersection and product of two ideals](../../operations-on-ideals/sum-intersection-product-of-ideals.md)
- [Noetherian ring](../../../noetherian-and-artinian-rings/noetherian-ring.md)
- [Ratliff–Rush closure as a union of colons](colon-union.md)

## Expansion

To compare consecutive colons, multiply the containment defining a colon by one more copy of the ideal, using the multiplication law for ideal powers.

## Related results

- [Testing a generating set suffices for the colon of a submodule](https://github.com/facebookresearch/atlas-lean/blob/5cc786c2cc48044a212cc87facbf4d3a18242608/graph/roadmap/RingTheory/commutative-rings/colon-ideals-and-ideal-quotients/testing-a-generating-set.md)

## Sources

- Maria Evelina Rossi and Irena Swanson, [*Notes on the behavior of the Ratliff-Rush filtration*](https://arxiv.org/pdf/math/0209308v1), *Contemporary Mathematics* **331** (2003), 313–328, DOI `10.1090/conm/331/05916`. Locators in arXiv:math/0209308v1: introduction, p. 2, paragraph on stabilization of the union, in the regular-ideal setting.
- Tony J. Puthenpurakal and Fahed Zulfeqarr, [*Ratliff-Rush filtrations associated with ideals and modules over a Noetherian ring*](https://arxiv.org/pdf/math/0608498v2), *Journal of Algebra* **311** (2007), 551–583, DOI `10.1016/j.jalgebra.2007.01.006`. Locators in arXiv:math/0608498v2: §1, ascending chain and Remarks 1.1(a)–(b), p. 3, specialized to the module $R$.

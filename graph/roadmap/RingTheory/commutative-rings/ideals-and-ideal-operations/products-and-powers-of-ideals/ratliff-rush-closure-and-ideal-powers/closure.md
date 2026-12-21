# Ratliff–Rush closure of an ideal

For an ideal $I$ of a commutative Noetherian ring $R$ with identity, its **Ratliff–Rush closure** in the colon-union convention is

$$\widetilde I=\bigcup_{k\geq 1}(I^{k+1}:I^k).$$

The terms use ordinary ideal powers and ideal quotients in $R$. An ideal is **Ratliff–Rush closed** when it equals $\widetilde I$. A *regular ideal* means an ideal containing a non-zero-divisor of $R$.

## Depends on

- [Colon of two ideals](../../operations-on-ideals/colon-ideal.md)
- [Sum, intersection and product of two ideals](../../operations-on-ideals/sum-intersection-product-of-ideals.md)
- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Ideal of a ring](../../ideal.md)
- [Noetherian ring](../../../../noetherian-and-artinian-rings/noetherian-ring.md)
- [Non-zero-divisor](../../../../../GroupTheory/group-rings/ore-condition-for-group-algebras/is-non-zero-divisor.md)

## Proof depends on

None; this is a definition.

## Expansion

The definition needs the sequence of all ordinary ideal powers, including the zeroth power equal to the whole ring.

## Related results

- [Testing a generating set suffices for the colon of a submodule](https://github.com/facebookresearch/atlas-lean/blob/5cc786c2cc48044a212cc87facbf4d3a18242608/graph/roadmap/RingTheory/commutative-rings/colon-ideals-and-ideal-quotients/testing-a-generating-set.md)

## Sources

- Maria Evelina Rossi and Irena Swanson, [*Notes on the behavior of the Ratliff-Rush filtration*](https://arxiv.org/pdf/math/0209308v1), *Contemporary Mathematics* **331** (2003), 313–328, DOI `10.1090/conm/331/05916`. Locators in arXiv:math/0209308v1: introduction, p. 1, the associated ideal and closedness for regular ideals.
- Tony J. Puthenpurakal and Fahed Zulfeqarr, [*Ratliff-Rush filtrations associated with ideals and modules over a Noetherian ring*](https://arxiv.org/pdf/math/0608498v2), *Journal of Algebra* **311** (2007), 551–583, DOI `10.1016/j.jalgebra.2007.01.006`. Locators in arXiv:math/0608498v2: introduction, p. 1, and §1, Remarks 1.1(a)–(b), p. 3, for the colon-union definition for any ideal, taking the module to be the ring.

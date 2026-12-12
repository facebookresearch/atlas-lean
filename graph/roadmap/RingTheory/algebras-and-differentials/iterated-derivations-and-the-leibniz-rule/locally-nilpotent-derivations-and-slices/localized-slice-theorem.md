# The polynomial-ring description after inverting a local-slice derivative

Let $B$ be a commutative integral domain containing $\mathbb Q$ and $D$ a nonzero locally nilpotent derivation on $B$. Put $A=\ker D$. If $r\in B$ satisfies $c=D(r)\ne0$ and $D(c)=0$, then

$$ B[1/c]=A[1/c][r],$$

where the right side is a polynomial algebra in the single element $r$ over $A[1/c]$. In this localization $r/c$ is a slice for the extended derivation. The polynomial-ring statement is made after inverting $c$, not necessarily over $A$ before localization.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Domain: a nontrivial ring in which nonzero elements can be cancelled](../../../../Algebra/rings-and-fields/domain.md)
- [Field](../../../../Algebra/rings-and-fields/field.md)
- [Subring containing the identity](../../../../Algebra/rings-and-fields/subring-with-identity.md)
- [Prime ideals of a localization correspond to the prime ideals disjoint from the inverted set](../../../ideals-and-constructions/localization-of-ideals-and-submodules/localization-prime-correspondence.md)
- [Local nilpotence of a derivation](local-nilpotence.md)
- [Slices and local slices of a locally nilpotent derivation](slices.md)
- [Polynomials in one variable over a semiring](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)

## Proof depends on

- [A slice gives a polynomial ring over the kernel](slice-theorem.md)
- [Slices and local slices of a locally nilpotent derivation](slices.md)
- [Prime ideals of a localization correspond to the prime ideals disjoint from the inverted set](../../../ideals-and-constructions/localization-of-ideals-and-submodules/localization-prime-correspondence.md)

## Expansion

The missing input is localization of the derivation at powers of a nonzero constant in the full domain setting and identification of the localized kernel.

## Related results

- [A relative derivation with values in a semimodule](https://github.com/facebookresearch/atlas-lean/blob/d7fd42d0926f5d1266c5f6ad1f388c4515f336b2/graph/roadmap/RingTheory/algebras-and-differentials/differentials-and-infinitesimal-lifting/derivations-and-square-zero-lifts/relative-derivation.md)

## Sources

- Daniel Daigle, [*Locally nilpotent derivations and the structure of rings*](https://arxiv.org/pdf/1806.10742v1), arXiv:1806.10742v1 (2018), §1.1(iii), p. 2, for domains containing the rationals.
- Nikhilesh Dasgupta and Sergey Gaifullin, [*On locally nilpotent derivations of polynomial algebra in three variables*](https://arxiv.org/pdf/2306.00510v1), arXiv:2306.00510v1 (2023), §2, Proposition 2.6, pp. 5–6, for affine domains over a characteristic-zero field.
- Harm Derksen, [*Locally Nilpotent Derivations*](https://sites.lsa.umich.edu/hderksen/wp-content/uploads/sites/614/2018/09/LND1.pdf), author’s PDF of 24 July 2014, §4, discussion following Definition 4.7, pp. 6–7, for the rescaled slice.

# Factors of nonzero constants of a locally nilpotent derivation

Let $B$ be a commutative integral domain of characteristic zero and $D$ a nonzero locally nilpotent derivation of $B$. Write $A=\ker D=\{b\in B:D(b)=0\}$. If $x,y\in B$ are nonzero and $xy\in A$, then $x\in A$ and $y\in A$. This is factorial closedness of $A$ in $B$; the assertion concerns nonzero products.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Domain: a nontrivial ring in which nonzero elements can be cancelled](../../../../Algebra/rings-and-fields/domain.md)
- [Subring containing the identity](../../../../Algebra/rings-and-fields/subring-with-identity.md)
- [Local nilpotence of a derivation](local-nilpotence.md)

## Proof depends on

- [The degree measured by a locally nilpotent derivation](degree.md)
- [Local nilpotence of a derivation](local-nilpotence.md)

## Expansion

The local proof inputs include the kernel subring and the product-degree rule in the full domain setting, without assuming a coefficient field.

## Related results

- [Vanishing logarithmic derivative detects constants](https://github.com/facebookresearch/atlas-lean/blob/4b1c0cd6696a0c079cebeb53f1db7f54c7b71971/graph/roadmap/FieldTheory/transcendental-extensions/differential-fields-and-logarithmic-derivatives/constants.md)

## Sources

- Daniel Daigle, [*Locally nilpotent derivations and the structure of rings*](https://arxiv.org/pdf/1806.10742v1), arXiv:1806.10742v1 (2018), §1.1(i), p. 2, for characteristic-zero domains.
- Nikhilesh Dasgupta and Sergey Gaifullin, [*On locally nilpotent derivations of polynomial algebra in three variables*](https://arxiv.org/pdf/2306.00510v1), arXiv:2306.00510v1 (2023), §2, p. 5, paragraph after the degree identities, for affine domains.
- Harm Derksen, [*Locally Nilpotent Derivations*](https://sites.lsa.umich.edu/hderksen/wp-content/uploads/sites/614/2018/09/LND1.pdf), author’s PDF of 24 July 2014, §3, Lemma 3.2 and proof, p. 5, for the degree argument over a characteristic-zero field.

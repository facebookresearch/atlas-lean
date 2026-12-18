# Relative cohomology Künneth isomorphism for CW pairs

Let $R$ be a [commutative ring with identity](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md), and let $(X,A)$ and $(Y,B)$ be CW pairs. Suppose that each [relative singular cohomology](../relative-cohomology.md) group $H^k(Y,B;R)$ is a [finitely generated](../../../../RingTheory/modules/finitely-generated-module.md) [free](../../../../LinearAlgebra/bases-and-dimension/free-module.md) $R$-module. Let $p_X:X\times Y\to X$ and $p_Y:X\times Y\to Y$ be the coordinate projections. The cross product defined by $u\times v=p_X^*(u)\smile p_Y^*(v)$, using the [cup product](../cup-product.md), gives an isomorphism of graded rings

$$
H^*(X,A;R)\otimes_R H^*(Y,B;R)
\longrightarrow H^*(X\times Y,(A\times Y)\cup(X\times B);R).
$$

For homogeneous classes, the multiplication on the tensor product is

$$
(u\otimes v)(u'\otimes v')
=(-1)^{|v||u'|}(u\smile u')\otimes(v\smile v'),
$$

where $|w|$ is the cohomological degree of a homogeneous class $w$.

## Depends on

- [Relative singular cohomology](../relative-cohomology.md)
- [The cup product in singular cohomology](../cup-product.md)
- [Finitely generated module](../../../../RingTheory/modules/finitely-generated-module.md)
- [Free module](../../../../LinearAlgebra/bases-and-dimension/free-module.md)
- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)

## Proof depends on

- [The cohomology long exact sequence of a pair](../cohomology-long-exact-sequence-pair.md)

## Sources

Allen Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 3.2, Theorem 3.18 and its proof, pp. 218–219; read in the author's PDF as captured on 19 November 2026, <https://web.archive.org/web/20261119151915/https://pi.math.cornell.edu/~hatcher/AT/AT.pdf> (SHA-256 bebb3032bf9021b956da3bd070eb6c67dc662cf849be9cdf6679f677560e5618).

# Relative cohomology Künneth isomorphism for CW pairs

Let $R$ be a [commutative ring with identity](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md), and let $(X,A)$ and $(Y,B)$ be [CW](../../homotopy-theory/cw-complex.md) pairs. Suppose that each [relative singular cohomology](../relative-cohomology.md) group $H^k(Y,B;R)$ is a [finitely generated](../../../../RingTheory/modules/finitely-generated-module.md) [free](../../../../LinearAlgebra/bases-and-dimension/free-module.md) $R$-module. Let $p_X:X\times Y\to X$ and $p_Y:X\times Y\to Y$ be the coordinate projections. The cross product defined by $u\times v=p_X^*(u)\smile p_Y^*(v)$, using the [cup product](../cup-product.md), gives an isomorphism of graded rings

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
- [CW complexes](../../homotopy-theory/cw-complex.md)

## Proof depends on

- [The cohomology long exact sequence of a pair](../cohomology-long-exact-sequence-pair.md)

## Expansion

- Prove the case $B=\varnothing$ (Hatcher, 2002, §3.2, Theorem 3.15 and its proof, pp. 216–218, which treats pairs $(X,A)$; the proof of Theorem 3.18 on p. 219 says this case was covered there).
- Prove that collapsing $B$ to a point reduces the claim to the case that $B$ is a single point (Hatcher, 2002, §3.2, proof of Theorem 3.18, p. 219).
- Prove the case that $B$ is a point $y_0$: the split short exact sequences of the pair $(Y,y_0)$ and of the triple $(X\times Y, X\times y_0\cup A\times Y, A\times Y)$, with the case $B=\varnothing$ for the middle and right cross products and the five-lemma, give the claim (Hatcher, 2002, §3.2, proof of Theorem 3.18, p. 219).

## Sources

Allen Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 3.2, Theorem 3.18 and its proof, pp. 218–219; read in the author's PDF as captured on 19 November 2026, <https://web.archive.org/web/20261119151915/https://pi.math.cornell.edu/~hatcher/AT/AT.pdf> (SHA-256 bebb3032bf9021b956da3bd070eb6c67dc662cf849be9cdf6679f677560e5618).

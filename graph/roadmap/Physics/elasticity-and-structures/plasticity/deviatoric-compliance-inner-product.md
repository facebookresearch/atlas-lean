# Compliance inner product on deviatoric stresses

Let $D$ be the real vector space of symmetric trace-free $3\times 3$ matrices, with Frobenius
inner product $\langle a,b\rangle_F=\sum_{i,j=1}^3 a_{ij}b_{ij}$. Let the linear elastic
operator $C\colon D\to D$ be self-adjoint and positive definite in this inner product.
Thus $\langle Ca,b\rangle_F=\langle a,Cb\rangle_F$ for all $a,b\in D$ and
$\langle a,Ca\rangle_F>0$ for every nonzero $a\in D$.

Then $C$ is invertible on $D$, and the compliance form

$$
\langle a,b\rangle_{C^{-1}}=\langle a,C^{-1}b\rangle_F
\qquad (a,b\in D)
$$

is a real inner product on $D$.

## Depends on

- [Deviatoric stresses](deviatoric-return-map-in-the-frobenius-metric/deviatoric-stresses.md)
- [Frobenius inner product as a double contraction](deviatoric-return-map-in-the-frobenius-metric/frobenius-inner-eq-sum-mul.md)
- [Positive-definite real or complex inner product](../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/complex-inner-product-and-its-induced-norm.md)
- [Moving an operator across the inner product](../../../Analysis/operator-theory/symmetric-operators-on-inner-product-spaces/moving-an-operator-across-the-inner-product.md)

## Proof depends on

- [Rank–nullity theorem](../../../LinearAlgebra/linear-maps-and-duality/rank-of-a-linear-map/rank-nullity-theorem/rank-nullity.md)

## Expansion

The inner-product assertion is derived here. Check the use of rank–nullity on $D$ and
verify symmetry and strict positivity of the form defined by the inverse. Check the
compliance convention against the computational plasticity reference, in particular
whether the elastic operator acts on the deviatoric space alone.

## Sources

- [Return mapping](README.md#sources) for the constitutive convention to be checked.

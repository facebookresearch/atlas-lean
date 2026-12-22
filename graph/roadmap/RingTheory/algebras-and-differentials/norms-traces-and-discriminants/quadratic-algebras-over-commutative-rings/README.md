# Quadratic algebras over commutative rings

Given a type $R$ and $a,b\in R$, the underlying type of the quadratic algebra consists of ordered pairs in $R$. When $R$ is a commutative ring, write $(x,y)$ as $x+y\omega$. The zero and unit are $(0,0)$ and $(1,0)$; the structure map is $r\mapsto(r,0)$, addition and additive inverses are componentwise, and $\omega^2=a+b\omega$. Thus the product of $(x,y)$ and $(u,v)$ is $(xu+ayv,xv+yu+byv)$.

## Idea

One can reduce every product to the two basis terms by replacing each occurrence of $\omega^2$. With $a=-1$ and $b=0$ over the reals this gives ordinary complex multiplication; with $a=b=0$ the extra basis element instead squares to zero.

## Statements

- [Pairs with a prescribed quadratic multiplication law (`QuadraticAlgebra`)](pairs-with-a-prescribed-quadratic-multiplication.md)
- [The square of the distinguished generator (`QuadraticAlgebra.omega_mul_omega_eq_mk`)](the-square-of-the-distinguished-generator.md) — This is the reduction rule determining products in the displayed coordinates.
- [The matrix of a map in the quadratic bases (`QuadraticAlgebra.toMatrix_algHom`)](the-matrix-of-a-map-in-the-quadratic-bases.md) — This exhibits how a homomorphism acts on the two coordinates.
- [Changing the coefficient semiring (`QuadraticAlgebra.baseChangeEquiv`)](changing-the-coefficient-semiring.md) — This explains which parameters to use after extending scalars.
- [Presenting a quadratic extension in pair coordinates (`Algebra.IsQuadraticExtension.exists_algEquiv_quadraticAlgebra`)](presenting-a-quadratic-extension-in-pair-coordin.md) — This identifies the abstract quadratic extensions to which the coordinate model applies.

# Pairs with a prescribed quadratic multiplication law

Given a type $R$ and $a,b\in R$, the underlying type of the quadratic algebra consists of ordered pairs in $R$. When $R$ is a commutative ring, write $(x,y)$ as $x+y\omega$. The zero and unit are $(0,0)$ and $(1,0)$; the structure map is $r\mapsto(r,0)$, addition and additive inverses are componentwise, and $\omega^2=a+b\omega$. Thus the product of $(x,y)$ and $(u,v)$ is $(xu+ayv,xv+yu+byv)$.

## Sources

Source: Mathlib, [`QuadraticAlgebra`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/QuadraticAlgebra/Defs.lean#L42 "QuadraticAlgebra").

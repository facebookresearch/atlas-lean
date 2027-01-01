# Bounded-loss counts act on completed Novikov sums

Let $\mathbb K$ be a field and $\Gamma$ an additive abelian group with homomorphisms $\omega:\Gamma\to\mathbb R$ and $c:\Gamma\to\mathbb Z$. The Novikov ring $\Lambda$ consists of sums $\sum_A a_A e^A$ over $\Gamma$ with coefficients in $\mathbb K$ and finite support below each weight level: for every real $C$, only finitely many $A$ have $a_A\ne0$ and $\omega(A)\le C$. Multiplication extends $e^Ae^B=e^{A+B}$ by convolution.

Let $X,Y$ be graded action sets over these data. Each has a free $\Gamma$-action with finitely many orbits, a real action value $\mathcal A$ and an integer degree $|\cdot|$, with

$$
\mathcal A(e^A x)=\mathcal A(x)+\omega(A),\qquad |e^A x|=|x|-2c(A).
$$

The module $C(X)$ consists of formal sums $u=\sum_{x\in X}u_x x$ over $\mathbb K$ with only finitely many nonzero terms of action at most $C$ for every real $C$. Scalars act by extending $e^A\cdot x=e^A x$ by convolution. Write $C_k(X)$ for the $\mathbb K$-subspace supported in degree $k\in\mathbb Z$, and likewise for $Y$.

A **count** from $X$ to $Y$ of degree $d\in\mathbb Z$ with action loss at most $\delta\in[0,\infty)$ is a function $n:Y\times X\to\mathbb K$ satisfying:

1. If $n(y,x)\ne0$, then $\mathcal A(y)\ge\mathcal A(x)-\delta$ and $|y|=|x|+d$.
2. For every $x\in X$ and $C\in\mathbb R$, only finitely many $y\in Y$ satisfy $n(y,x)\ne0$ and $\mathcal A(y)\le C$.
3. For all $A\in\Gamma$, $x\in X$ and $y\in Y$, one has $n(e^A y,e^A x)=n(y,x)$.

Every such count defines a $\Lambda$-linear map $T_n:C(X)\to C(Y)$ by

$$
T_n u=\sum_{y\in Y}\left(\sum_{x\in X} n(y,x)u_x\right)y.
$$

Each inner sum has only finitely many nonzero terms. For every $k$, $T_n(C_k(X))\subseteq C_{k+d}(Y)$. The operator determines $n$: its value on the singleton input $x$ has coefficient $n(y,x)$ at $y$. These assertions do not require $C_k(X)$ to be a $\Lambda$-submodule or a completed sum to have only finitely many degrees.

## Depends on

- [Sums that are finite below every action level form a free module over the Novikov ring](sums-finite-below-every-action-level.md)
- [Finite set](../../../../../../SetTheory/finite-sets/finite-set.md)
- [Sum over a finite set](../../../../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum.md)
- [Linear map](../../../../../../Algebra/modules/linear-map.md)

## Proof depends on

- [A finite dependent sum of finite sets](../../../../../../SetTheory/finite-sets/a-finite-dependent-sum-of-finite-sets/a-finite-dependent-sum-of-finite-sets.md): at output level $C$, only supported inputs of action at most $C+\delta$ contribute.
- [Sum over a finite Cartesian product](../../../../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum-prod-type.md): bound scalar weights and input actions separately before regrouping.
- [Reindexing a finite sum by a bijection](../../../../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum-nbij.md): use $n(y,e^A x)=n(e^{-A}y,x)$.

## Sources

Counts are defined here and the operator result is derived here.

- ATLAS, [Novikov rings and Novikov fields in symplectic topology](novikov-rings-and-novikov-fields.md), for the coefficient ring only.

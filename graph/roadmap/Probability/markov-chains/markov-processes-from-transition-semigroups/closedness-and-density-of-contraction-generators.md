# Closedness and dense domain of a contraction semigroup generator

Let $(S(t))_{t\ge 0}$ be a [strongly continuous contraction semigroup](../../../Analysis/operator-theory/strongly-continuous-contraction-semigroups.md) on a real Banach space $X$. Its generator $A$ is the right norm derivative at zero, with domain $D(A)$ consisting of the $x$ for which that derivative exists. Then $D(A)$ is dense in $X$ and $A$ is closed.

## Proof

For every $x\in X$ and $t>0$, the [integral identities](../../../Analysis/operator-theory/integral-identities-for-semigroup-generators.md) give $t^{-1}\int_0^t S(s)x\,ds\in D(A)$. These averages tend to $x$ in norm as $t\downarrow 0$ by strong continuity, so the domain is dense.

Suppose $x_n\in D(A)$, $x_n\to x$ and $Ax_n\to y$ in norm. For each $t\ge0$,

$$S(t)x_n-x_n=\int_0^t S(s)Ax_n\,ds.$$

The left-hand side converges to $S(t)x-x$ by boundedness of $S(t)$. On the right the error in replacing $Ax_n$ by $y$ is bounded by $t\|Ax_n-y\|$. It follows that $S(t)x-x=\int_0^t S(s)y\,ds$. Dividing by $t>0$ and letting $t\downarrow0$ gives $x\in D(A)$ and $Ax=y$, proving closedness.

## Depends on

- [Strongly continuous contraction semigroups, generators and cores](../../../Analysis/operator-theory/strongly-continuous-contraction-semigroups.md)

## Proof depends on

- [Integral identities for a strongly continuous semigroup and its generator](../../../Analysis/operator-theory/integral-identities-for-semigroup-generators.md)

## Sources

- A. Pazy, *Semigroups of Linear Operators and Applications to Partial Differential Equations*, Applied Mathematical Sciences 44, Springer (1983), Chapter 1, Theorem 2.4 and Corollary 2.5, [DOI:10.1007/978-1-4612-5561-1](https://doi.org/10.1007/978-1-4612-5561-1).

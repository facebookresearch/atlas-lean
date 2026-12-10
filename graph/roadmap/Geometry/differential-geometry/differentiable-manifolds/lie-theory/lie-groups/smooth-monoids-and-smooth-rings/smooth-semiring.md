# Smooth semiring

Let $\mathbb{k}$ be a nontrivially normed field, $E$ a normed space over $\mathbb{k}$, $I$ a model with corners on $E$ with model space $H$, and $n$ a smoothness exponent: a natural number, $\infty$, or $\omega$ (analytic).

Let $R$ be a semiring with a topology and an atlas of charts to $H$. Then $R$ is a $C^n$ semiring modelled on $I$ when:

1. $R$ is a $C^n$ manifold modelled on $I$;
2. addition $R\times R\to R$, $(a,b)\mapsto a+b$, is $C^n$;
3. multiplication $R\times R\to R$, $(a,b)\mapsto ab$, is $C^n$;

where $R\times R$ is modelled on the product model with corners $I\times I$. When $R$ is a ring, this is a $C^n$ ring.

## Sources

- Mathlib, [`ContMDiffRing`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/Algebra/Structures.lean#L30 "ContMDiffRing").

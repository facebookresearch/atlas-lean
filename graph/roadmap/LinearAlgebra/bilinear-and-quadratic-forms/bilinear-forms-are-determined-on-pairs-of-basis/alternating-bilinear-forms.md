# Alternating bilinear forms

Let $R$ be a commutative semiring, $M$ an $R$-module with addition forming a commutative monoid, and $B\colon M\times M\to R$ a form that is $R$-linear in each variable.

The form $B$ is **alternating** if

$$
B(x,x)=0 \qquad \text{for every }x\in M.
$$

This tests the diagonal even in characteristic two. On the zero module the condition holds automatically.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [`LinearMap.BilinForm.IsAlt`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/BilinearForm/Properties.lean#L236 "LinearMap.BilinForm.IsAlt").
- Underlying definition: [`LinearMap.IsAlt`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/SesquilinearForm/Basic.lean#L241-L242 "LinearMap.IsAlt").

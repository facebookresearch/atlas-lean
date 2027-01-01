# Nondegenerate bilinear forms

Let $R$ be a commutative semiring, $M$ an $R$-module with addition forming a commutative monoid, and $B\colon M\times M\to R$ a form that is $R$-linear in each variable.

The form $B$ is **nondegenerate** if both conditions hold:

- For each $x\in M$, if $B(x,y)=0$ for every $y\in M$, then $x=0$.
- For each $y\in M$, if $B(x,y)=0$ for every $x\in M$, then $y=0$.

No symmetry is assumed. Both conditions hold on the zero module.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [`LinearMap.BilinForm.Nondegenerate`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/BilinearForm/Properties.lean#L291-L292 "LinearMap.BilinForm.Nondegenerate").
- Underlying definitions: [`LinearMap.Nondegenerate`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/SesquilinearForm/Basic.lean#L546-L547 "LinearMap.Nondegenerate"), [`LinearMap.SeparatingLeft`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/SesquilinearForm/Basic.lean#L527-L528 "LinearMap.SeparatingLeft"), [`LinearMap.SeparatingRight`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/SesquilinearForm/Basic.lean#L542-L543 "LinearMap.SeparatingRight").

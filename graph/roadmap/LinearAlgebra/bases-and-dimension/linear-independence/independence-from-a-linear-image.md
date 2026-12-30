# Linear independence detected by a linear map

Let $R$ be a semiring, let $M$ and $N$ be left $R$-modules, and let $f:M\to N$ be $R$-linear. For any family $(v_i)_{i\in I}$ in $M$, if $(f(v_i))_{i\in I}$ is linearly independent over $R$, then $(v_i)_{i\in I}$ is linearly independent over $R$. The map $f$ need not be injective. Here independence means that two finitely supported families of coefficients giving the same linear combination must coincide.

## Sources

- Mathlib, [`LinearIndependent.of_comp`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/LinearIndependent/Defs.lean#L310 "LinearIndependent.of_comp").

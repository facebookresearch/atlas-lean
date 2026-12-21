# The linear combination map for a finite family

Let $I$ be a finite set and $R$ a semiring, not necessarily commutative. Let $M$ be a commutative additive monoid with a left $R$-module structure. Fix a family $v:I\to M$.

The **linear combination map** of $v$ is the $R$-linear map

$$
L_v:R^I\longrightarrow M,\qquad L_v(c)=\sum_{i\in I} c(i)\,v(i).
$$

Here $R^I$ is the module of all functions $I\to R$ with pointwise operations. If $I$ is empty, the sum is zero.

Source: Mathlib, [`Fintype.linearCombination`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Finsupp/LinearCombination.lean#L313-L316 "Fintype.linearCombination").

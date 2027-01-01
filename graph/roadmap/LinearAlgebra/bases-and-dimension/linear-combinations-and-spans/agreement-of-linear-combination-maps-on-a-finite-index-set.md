# Agreement of linear combination maps on a finite index set

Let $I$ be a finite set, $R$ a semiring and $M$ a commutative additive monoid with a left $R$-module structure. Fix a family $v:I\to M$.

Write $R^I$ for all functions from $I$ to $R$ and $R^{(I)}$ for the finitely supported functions, both with pointwise operations. Let $J:R^I\to R^{(I)}$ be the inverse of the linear equivalence that forgets the support, so $J(c)(i)=c(i)$.

Consider the two $R$-linear maps

$$
\begin{aligned}
S_v:R^{(I)}&\longrightarrow M, & S_v(u)&=\sum_{i\in\operatorname{supp}(u)} u(i)\,v(i),\\
L_v:R^I&\longrightarrow M, & L_v(c)&=\sum_{i\in I} c(i)\,v(i),
\end{aligned}
$$

where $\operatorname{supp}(u)=\{i\in I:u(i)\ne 0\}$ and an empty sum is zero. Then $S_v\circ J=L_v$ as linear maps from $R^I$ to $M$.

Source: Mathlib, [`Finsupp.linearCombination_eq_fintype_linearCombination`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Finsupp/LinearCombination.lean#L336-L339 "Finsupp.linearCombination_eq_fintype_linearCombination").

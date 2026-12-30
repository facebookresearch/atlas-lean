# Sum of a multiplicative shift of a primitive additive character

Let $R$ be a finite commutative ring with decidable equality and $A$ an integral domain. Let $\psi:R\to A$ satisfy $\psi(0)=1$ and $\psi(x+y)=\psi(x)\psi(y)$ for all $x,y\in R$. Suppose $\psi$ is primitive: for each nonzero $a\in R$ there is an $x\in R$ with $\psi(ax)\ne 1$. Then for every $b\in R$,

$$
\sum_{x\in R}\psi(xb)=
\begin{cases}
|R|\cdot 1_A & \text{if } b=0,\\
0 & \text{if } b\ne 0.
\end{cases}
$$

Source: Mathlib, [AddCharacter, line 257](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/LegendreSymbol/AddCharacter.lean#L257 "AddChar.sum_mulShift").

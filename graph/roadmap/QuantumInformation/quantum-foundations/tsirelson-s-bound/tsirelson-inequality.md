# Tsirelson's inequality for CHSH tuples

Let $R$ be a ring with a partial order and an involution $x\mapsto x^{\ast}$ that preserves addition and reverses products, $(x+y)^{\ast}=x^{\ast}+y^{\ast}$ and $(xy)^{\ast}=y^{\ast}x^{\ast}$, such that $x\le y$ holds exactly when $y-x$ is a finite sum of elements of the form $s^{\ast}s$. Suppose also that $R$ is an algebra over $\mathbb R$ in which multiplying by a nonnegative real number preserves the order, multiplying a nonnegative element by real numbers is monotone in the scalar, and $(r\,x)^{\ast} = r\,x^{\ast}$ for every real $r$.

Let $A_0, A_1, B_0, B_1\in R$ form a CHSH tuple: each of them satisfies $x^{\ast}=x$ and $x^2=1$, and each $A_i$ commutes with each $B_j$. Then

$$A_0B_0 + A_0B_1 + A_1B_0 - A_1B_1 \le (\sqrt 2)^3\cdot 1 = 2\sqrt 2\cdot 1.$$

No commutation is assumed between $A_0$ and $A_1$, or between $B_0$ and $B_1$.

Source: Mathlib, [`tsirelson_inequality`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Star/CHSH.lean#L164 "tsirelson_inequality").

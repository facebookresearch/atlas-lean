# Natural-number operations defined by iterating the preceding rank

For $n,m,k\in\mathbb N$, define $H_0(m,k)=k+1$. At right argument zero, put $H_1(m,0)=m$, $H_2(m,0)=0$ and $H_j(m,0)=1$ for $j\ge3$. At positive right arguments use

$$H_{n+1}(m,k+1)=H_n\bigl(m,H_{n+1}(m,k)\bigr).$$

Source: Mathlib, [Hyperoperation, line 36](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Nat/Hyperoperation.lean#L36 "hyperoperation").

# Two floor quotients combine into one

Let $m$ be any integer and let $n,k$ be nonnegative integers. Write $Q(a,b)=\lfloor a/b\rfloor$ for integers $a$ and $b>0$, and set $Q(a,0)=0$. Then $Q(Q(m,n),k)=Q(m,nk)$.

Source: Mathlib, [`Int.fdiv_fdiv_eq_fdiv_mul`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Int/DivMod.lean#L27 "Int.fdiv_fdiv_eq_fdiv_mul").

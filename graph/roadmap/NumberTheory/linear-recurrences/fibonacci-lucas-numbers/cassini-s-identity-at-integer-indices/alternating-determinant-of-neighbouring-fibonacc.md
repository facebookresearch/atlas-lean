# Alternating determinant of neighbouring Fibonacci terms

Let $F_n$ be the integer-indexed Fibonacci sequence, with $F_0=0$, $F_1=1$ and $F_{n+2}=F_{n+1}+F_n$ for all integers $n$. Write $|n|$ for the absolute value. Then

$$F_{n+1}F_{n-1}-F_n^2=(-1)^{|n|}.$$

Source: Mathlib, [Lemmas, line 31](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Int/Fib/Lemmas.lean#L31 "Int.fib_succ_mul_fib_pred_sub_fib_sq").

# The Fibonacci term indexed by a greatest common divisor

Let $F_0=0$, $F_1=1$, and $F_{k+2}=F_k+F_{k+1}$ for natural $k$. For any $m,n\ge0$,

$$F_{\gcd(m,n)}=\gcd(F_m,F_n).$$

The convention is $\gcd(0,0)=0$.

Source: Mathlib, [Basic, line 228](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Nat/Fib/Basic.lean#L228 "Nat.fib_gcd").

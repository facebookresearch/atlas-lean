# Adding prime-factor counts under multiplication

For positive integers $n$ define $\lambda(n)=(-1)^{\Omega(n)}$, where $\Omega(n)$ counts prime factors with multiplicity; put $\lambda(0)=0$. Then $\lambda(mn)=\lambda(m)\lambda(n)$ for all natural $m,n$, whether or not they are coprime.

Source: Mathlib, [Liouville, line 44](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/ArithmeticFunction/Liouville.lean#L44 "ArithmeticFunction.liouville_apply_mul").

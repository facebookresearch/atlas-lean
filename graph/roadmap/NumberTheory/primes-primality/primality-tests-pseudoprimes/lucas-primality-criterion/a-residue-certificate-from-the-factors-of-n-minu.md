# A residue certificate from the factors of n minus one

A natural number $n$ is prime if and only if there exists a residue $a$ modulo $n$ such that $a^{n-1}=1$ and $a^{(n-1)/q}\ne1$ for every prime divisor $q$ of $n-1$. The exponents use natural-number subtraction. For $n=0$ or $1$, the positive primes all divide $n-1=0$ and the required inequality fails because the exponent is zero. For $n=2$, the prime-divisor tests are vacuous and $a=1$ is a witness.

Source: Mathlib, [`lucas_primality_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/LucasPrimality.lean#L74 "lucas_primality_iff").

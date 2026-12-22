# Lucas primality criterion

A natural number $n$ is prime if and only if there exists a residue $a$ modulo $n$ such that $a^{n-1}=1$ and $a^{(n-1)/q}\ne1$ for every prime divisor $q$ of $n-1$. The exponents use natural-number subtraction. For $n=0$ or $1$, the positive primes all divide $n-1=0$ and the required inequality fails because the exponent is zero. For $n=2$, the prime-divisor tests are vacuous and $a=1$ is a witness.

## Idea

For $n>1$ the first power test makes $a$ a unit whose order divides $n-1$. Any proper divisor of $n-1$ divides $(n-1)/q$ for at least one prime $q\mid n-1$. The remaining tests therefore force the order to be exactly $n-1$. Its powers then exhaust the nonzero residues, which makes $n$ prime. Conversely a prime modulus has a cyclic unit group of order $n-1$.

## Statements

- [A residue certificate from the factors of n minus one](a-residue-certificate-from-the-factors-of-n-minu.md) — `lucas_primality_iff`.

## In Mathlib

- [`lucas_primality`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/LucasPrimality.lean#L40 "lucas_primality") — a witness certifies primality.
- [`reverse_lucas_primality`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/LucasPrimality.lean#L58 "reverse_lucas_primality") — a prime modulus admits such a witness.

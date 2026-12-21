# Bounding the increase of the prime count by a totient

Let $a,k,n$ be natural numbers with $1\le a\le k$. Write $\pi(x)$ for the number of primes at most $x$ and $\varphi(a)$ for the number of residues modulo $a$ coprime to $a$. Then

$$\pi(k+n)\le \pi(k)+\varphi(a)\bigl(\lfloor n/a\rfloor+1\bigr).$$

Source: Mathlib, [PrimeCounting, line 282](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/PrimeCounting.lean#L282 "Nat.primeCounting_add_le").

# Euler's totient function

For a natural number $n$, Euler’s totient $\varphi(n)$ counts the natural numbers $a<n$ for which $\gcd(a,n)=1$. Zero is included among the candidate residues. The range is empty at $n=0$ and consists only of zero at $n=1$, so $\varphi(0)=0$ and $\varphi(1)=1$.

## Idea

For modulus twelve, cross out the multiples of two or three among the residues from zero to eleven. The survivors are $1,5,7,11$: those four residues are what the totient counts.

## Statements

- [Euler's totient function](euler-totient.md) — `Nat.totient`.
- [Prime factors above a threshold and their totient factor](prime-factors-above-a-threshold.md)
- [An explicit lower bound for φ(r)/r](explicit-lower-bound-for-totient-ratio.md)

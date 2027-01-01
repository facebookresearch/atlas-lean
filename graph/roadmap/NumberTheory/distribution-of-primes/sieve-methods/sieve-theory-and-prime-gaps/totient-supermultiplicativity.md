# Supermultiplicativity of Euler's totient

For all nonnegative integers $a$ and $b$, without a coprimality assumption,

$$
\varphi(a)\varphi(b)\le \varphi(ab).
$$

Here $\varphi(n)$ counts the integers $k$ with $0\le k<n$ and
$\gcd(k,n)=1$. In particular $\varphi(0)=0$, so both sides vanish when
either factor is zero.

## Sources

- The Mathlib community, *Mathlib* at revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `Mathlib.Data.Nat.Totient`, `Nat.totient_super_multiplicative`.

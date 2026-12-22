# Greatest common divisors of Fibonacci numbers

Let $F_0=0$, $F_1=1$, and $F_{k+2}=F_k+F_{k+1}$ for natural $k$. For any $m,n\ge0$,

$$F_{\gcd(m,n)}=\gcd(F_m,F_n).$$

The convention is $\gcd(0,0)=0$.

## Idea

The Euclidean algorithm reduces a pair of indices. Fibonacci addition formulas let one make the same reduction inside the greatest common divisor of the two terms.

## Statements

- [The Fibonacci term indexed by a greatest common divisor](the-fibonacci-term-indexed-by-a-greatest-common.md) — `Nat.fib_gcd`.

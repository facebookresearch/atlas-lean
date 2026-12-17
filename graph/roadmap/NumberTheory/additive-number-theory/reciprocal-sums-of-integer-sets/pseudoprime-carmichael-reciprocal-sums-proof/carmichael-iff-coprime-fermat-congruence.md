# Carmichael numbers by the coprime-base Fermat congruence

A natural number $n > 1$ is a
[Carmichael number](../../../primes-primality/primality-tests-pseudoprimes/carmichael-numbers/is-carmichael-number.md)
if and only if $n$ is composite and $a^{n-1} \equiv 1 \pmod n$ for every integer $a$ coprime to $n$.

## Depends on

- [Carmichael numbers](../../../primes-primality/primality-tests-pseudoprimes/carmichael-numbers/is-carmichael-number.md)
- [Composite numbers](../../../primes-primality/composite-numbers/is-composite.md)

## Proof depends on

- [Korselt's criterion](../../../primes-primality/primality-tests-pseudoprimes/carmichael-numbers/is-carmichael-number-iff-korselt.md)

## Proof sketch

If $n$ is a Carmichael number and $\gcd(a, n) = 1$, then $a^n \equiv a \pmod n$ and $a$ is invertible
modulo $n$, so $a^{n-1} \equiv 1 \pmod n$. Conversely, if $n$ is composite and $a^{n-1} \equiv 1$ for
every $a$ coprime to $n$, then $n$ satisfies Korselt's criterion: for $p^2 \mid n$ an element of order
$p$ modulo $p^2$ would give $p \mid n - 1$, which is impossible, and for $p \mid n$ a primitive root modulo
$p$ (lifted to be coprime to $n$) gives $p - 1 \mid n - 1$. Korselt's criterion then makes $n$ a
Carmichael number.

## Sources

- Jonathan Bayless and Paul Kinlaw, *Explicit Bounds for the Sum of Reciprocals of Pseudoprimes and
  Carmichael Numbers*, Journal of Integer Sequences 20 (2017), Article 17.6.4, §1, p. 1 (a Carmichael
  number is an $a$-pseudoprime for every $a$ coprime to it) and §2, Lemma 1 (Korselt's criterion, citing
  Crandall and Pomerance, *Prime Numbers: A Computational Perspective*, Theorem 3.4.6), p. 2:
  <https://cs.uwaterloo.ca/journals/JIS/VOL20/Bayless/bayless3.html>.

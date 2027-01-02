# Square divisors of base-2 pseudoprimes

Let $n$ be a composite positive integer with $2^{n-1} \equiv 1 \pmod n$. If $p$ is a prime with
$p^2 \mid n$, then $p$ is a [Wieferich prime](../../../../primes-primality/special-primes/wieferich-primes/is-wieferich-prime.md),
that is, $2^{p-1} \equiv 1 \pmod{p^2}$. Moreover, if $7 \mid n$, then $n \equiv 1 \pmod 3$. The
[corresponding statement for even pseudoprimes](../../../../primes-primality/primality-tests-pseudoprimes/pseudoprimes-and-carmichael-numbers/even-pseudoprimes/even-pseudoprime-wieferich-of-sq-dvd.md)
concerns the congruence $2^n \equiv 2 \pmod n$.

## Depends on

- [Composite numbers](../../../../primes-primality/composite-numbers/is-composite.md)
- [Wieferich primes](../../../../primes-primality/special-primes/wieferich-primes/is-wieferich-prime.md)

## Proof sketch

If $p^2 \mid n$, let $k$ be the order of $2$ modulo $p^2$; then $k \mid \varphi(p^2) = p(p-1)$ and
$k \mid n - 1$. Since $p \mid n$, $p$ does not divide $n - 1$, so $p \nmid k$ and hence $k \mid p - 1$,
which gives $2^{p-1} \equiv 1 \pmod{p^2}$. If $7 \mid n$, then $2^{n-1} \equiv 1 \pmod 7$; the order of
$2$ modulo $7$ is $3$, so $3 \mid n - 1$.

## Sources

- Jonathan Bayless and Paul Kinlaw, *Explicit Bounds for the Sum of Reciprocals of Pseudoprimes and
  Carmichael Numbers*, Journal of Integer Sequences 20 (2017), Article 17.6.4, §2, Lemma 2 and its proof,
  pp. 2–3: <https://cs.uwaterloo.ca/journals/JIS/VOL20/Bayless/bayless3.html>.

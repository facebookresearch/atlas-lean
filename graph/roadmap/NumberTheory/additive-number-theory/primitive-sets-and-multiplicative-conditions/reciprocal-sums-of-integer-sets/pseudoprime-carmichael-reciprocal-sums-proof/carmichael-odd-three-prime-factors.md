# Carmichael numbers are odd with at least three prime factors

Every [Carmichael number](../../../../primes-primality/primality-tests-pseudoprimes/pseudoprimes-and-carmichael-numbers/carmichael-numbers/is-carmichael-number.md)
is odd, squarefree and has at least three distinct prime factors.

## Depends on

- [Carmichael numbers](../../../../primes-primality/primality-tests-pseudoprimes/pseudoprimes-and-carmichael-numbers/carmichael-numbers/is-carmichael-number.md)

## Proof depends on

- [Korselt's criterion](../../../../primes-primality/primality-tests-pseudoprimes/pseudoprimes-and-carmichael-numbers/carmichael-numbers/is-carmichael-number-iff-korselt.md)

## Proof sketch

By Korselt's criterion a Carmichael number $n$ is composite, squarefree and $p - 1 \mid n - 1$ for each
prime $p \mid n$. If $n$ were even, an odd prime factor $p$ (one exists, as $n$ is squarefree and
composite) would give $2 \mid p - 1 \mid n - 1$, so $n$ odd, a contradiction. If $n = pq$ with primes
$p < q$, then $q - 1 \mid n - 1 = p(q - 1) + p - 1$ gives $q - 1 \mid p - 1$, which is impossible as
$0 < p - 1 < q - 1$.

## Sources

- Jonathan Bayless and Paul Kinlaw, *Explicit Bounds for the Sum of Reciprocals of Pseudoprimes and
  Carmichael Numbers*, Journal of Integer Sequences 20 (2017), Article 17.6.4, §2, the remark after
  Lemma 1, p. 2: <https://cs.uwaterloo.ca/journals/JIS/VOL20/Bayless/bayless3.html>.

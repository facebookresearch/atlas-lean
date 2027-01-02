# Classification of sifted numbers strictly below the cubic cutoff

For real $z>1$, let $P(z)=\prod_{p<z}p$, where the product is over primes strictly below
$z$ and an empty product is $1$. Write $a_n^+,a_n^-$ for the [Liouville weights](liouville-sign-and-complementary-support-weights.md).

For every integer $n$ with $1<n<z^3$ and $\gcd(n,P(z))=1$, exactly one of the following holds:

- $n$ is a prime with $n\ge z$ and $(a_n^+,a_n^-)=(0,2)$.
- $n=pq$ for primes $z\le p\le q$ and $(a_n^+,a_n^-)=(2,0)$.

The second case allows $p=q$. The first allows $n=z$ when $z$ is prime.
For $1<z\le 2$ the product is empty, so the coprimality condition is automatic.

## Depends on

- [Liouville sign and complementary support weights](liouville-sign-and-complementary-support-weights.md)

## Proof depends on

- [Prime factor bounds](../../../arithmetic-functions/special-integer-classes/pow-card-factors-le-of-le-prime-dvd.md)

## Expansion

Separate the bound on the number of prime factors counted with multiplicity from the two
cases and their weights. Keep the upper bound on $n$ strict.

## Sources

The classification, including the cases $n=z$ and $1<z<2$, is derived here. The
[parity weights](liouville-sign-and-complementary-support-weights.md) supply the sign convention.

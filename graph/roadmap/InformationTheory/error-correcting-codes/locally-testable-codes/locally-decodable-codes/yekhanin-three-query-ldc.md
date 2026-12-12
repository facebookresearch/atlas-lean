# Yekhanin 3-query locally decodable codes

For every Mersenne prime 2^t minus 1 there are 3-query locally decodable codes of length exp of k to the 1/t, so 3-query codes are subexponential unconditionally and of length exp of k to the O(1/log log k) if there are infinitely many Mersenne primes.

**Theorem (Yekhanin, 2008).** If $p = 2^t - 1$ is a Mersenne prime, then for every $k$ there is a binary linear $3$-query locally decodable code $C : \{0,1\}^k \to \{0,1\}^n$ tolerating a constant fraction of errors and of length

$$
n = \exp\bigl(O(k^{1/t})\bigr).
$$

Since $2^{t} - 1$ is prime for $t = 32582657$, there are $3$-query locally decodable codes of length $\exp(O(k^{1/32582657}))$; and if there are infinitely many Mersenne primes, there are $3$-query locally decodable codes of length $\exp(k^{O(1/\log\log k)})$ for infinitely many $k$.

## Expansion

Codewords are evaluations of sparse polynomials over $\mathbb{F}_{2^t}$ on a multiplicative subgroup of order $p$, with messages placed on a family of vectors in $\mathbb{F}_p^m$ satisfying combinatorial orthogonality (a nice subset). Decoding $x_i$ queries the codeword at three points along a line in the direction of the $i$-th vector; the Mersenne structure ensures that the order-$p$ subgroup of $\mathbb{F}_{2^t}^*$ contains three elements summing to zero appropriately, so the three answers sum to $x_i$. Large nice subsets are obtained from set systems with restricted intersections.

Key unstated prerequisites needed before this node is ready for formalization:

- Linear locally decodable codes from point–line incidences in finite vector spaces.
- Multiplicative subgroups of finite fields of Mersenne order.
- Set systems with restricted intersections modulo a prime.

## Depends on

- [Locally decodable codes and smooth decoders](../../../../TheoryOfComputation/pseudorandomness-and-one-way-functions/locally-decodable-codes/locally-decodable-codes-and-smooth-decoders.md)

## Proof depends on

- [Locally decodable codes and smooth decoders](../../../../TheoryOfComputation/pseudorandomness-and-one-way-functions/locally-decodable-codes/locally-decodable-codes-and-smooth-decoders.md)
- [Local decoding of Reed-Muller codes from punctured lines](../../reed-muller-codes-and-local-decoding/local-decoding-of-reed-muller-codes-along-lines.md)

## Sources

- S. Yekhanin, "Towards 3-query locally decodable codes of subexponential length", *Journal of the ACM* 55(1) (2008), Article 1, [doi:10.1145/1326554.1326555](https://doi.org/10.1145/1326554.1326555) (main theorems).

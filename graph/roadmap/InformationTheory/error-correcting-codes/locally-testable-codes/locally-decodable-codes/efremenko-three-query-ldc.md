# Efremenko 3-query locally decodable codes of subexponential length

Using matching vector families over the composite modulus 511, there are binary 3-query locally decodable codes of length exp(exp(O(sqrt(log k log log k)))) for messages of length k, and for each fixed r there are 2^r-query codes of even shorter length.

**Theorem (Efremenko, 2012).** A code $C : \{0,1\}^k \to \{0,1\}^n$ is a $(q, \delta, \varepsilon)$-locally decodable code if there is a randomized decoder that, given $i \in [k]$ and oracle access to any $w \in \{0,1\}^n$ with Hamming distance at most $\delta n$ from $C(x)$, makes at most $q$ queries to $w$ and outputs $x_i$ with probability at least $1 - \varepsilon$. There is an absolute constant $c > 0$ such that for every $\delta \in (0, 1/6)$ and every $k \ge 3$ there is a binary linear $(3, \delta, c\delta)$-locally decodable code $C : \{0,1\}^k \to \{0,1\}^n$ with

$$
n = \exp\Bigl(\exp\bigl(O(\sqrt{\log k \log\log k})\bigr)\Bigr)
$$

as $k \to \infty$. More generally, for every fixed $r \ge 2$ there are binary $2^r$-query locally decodable codes, tolerating a constant fraction of errors (with constants depending on $r$), of length $\exp\bigl(\exp(O_r(\sqrt[r]{\log k\, (\log\log k)^{r-1}}))\bigr)$.

## Expansion

Let $m = 511 = 7 \cdot 73$ and let $S \subset \mathbb{Z}_m \setminus \{0\}$ be the set of nonzero residues $s$ with $s \bmod 7 \in \{0, 1\}$ and $s \bmod 73 \in \{0, 1\}$, namely $S = \{1, 147, 365\}$. Grolmusz's set systems give $S$-matching vector families $u_1, \ldots, u_k, v_1, \ldots, v_k \in \mathbb{Z}_m^h$ with $\langle u_i, v_i \rangle = 0$ and $\langle u_i, v_j \rangle \in S$ for $i \ne j$, with $k = \exp(\Omega((\log h)^2/\log\log h))$. Codewords over $\mathbb{F}_{2^9}$, which contains a primitive $511$-th root of unity $\gamma$, are evaluations of $\sum_i x_i \gamma^{\langle u_i, z \rangle}$ over $z \in \mathbb{Z}_m^h$; the decoder for $x_i$ uses a polynomial $P(t) = a_0 + a_1 t^{b_1} + a_2 t^{b_2}$ over $\mathbb{F}_{2^9}$ with $P(\gamma^s) = 0$ for every $s \in S$ and $P(1) \ne 0$, which Efremenko exhibits for this particular $m$; this is what forces the restricted residue set $S$, since a three-term polynomial cannot vanish at every nontrivial root of unity. Querying the three positions $z, z + b_1 v_i, z + b_2 v_i$ for random $z$ recovers $x_i$; each query is uniformly distributed, so the error probability is $O(\delta)$, and a standard reduction (inner products with a random linear functional) converts the $\mathbb{F}_{2^9}$-code into a binary code with three bit queries.

Key unstated prerequisites needed before this node is ready for formalization:

- Locally decodable codes and smooth decoders.
- Grolmusz's $S$-matching vector families modulo composite numbers and the residue set $S = \{1, 147, 365\}$ modulo $511$.
- The three-term decoding polynomial over $\mathbb{F}_{2^9}$ and the reduction from a large alphabet to binary queries.

## Depends on

- [Locally decodable codes and smooth decoders](../../../../TheoryOfComputation/pseudorandomness-and-one-way-functions/locally-decodable-codes/locally-decodable-codes-and-smooth-decoders.md)

## Proof depends on

- [Locally decodable codes and smooth decoders](../../../../TheoryOfComputation/pseudorandomness-and-one-way-functions/locally-decodable-codes/locally-decodable-codes-and-smooth-decoders.md)
- [Yekhanin 3-query locally decodable codes](yekhanin-three-query-ldc.md)

## Sources

- K. Efremenko, "3-query locally decodable codes of subexponential length", *SIAM Journal on Computing* 41(6) (2012), 1694–1703, [doi:10.1137/090772721](https://doi.org/10.1137/090772721) (main theorems).

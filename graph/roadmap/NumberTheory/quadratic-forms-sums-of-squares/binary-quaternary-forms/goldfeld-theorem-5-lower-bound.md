# Goldfeld's stronger lower bound for L(1, \chi)

Let $E$ be an elliptic curve over $\mathbb{Q}$ of conductor $N$ that has complex multiplication, or whose $L$-function $L_E(s)$
comes from a cusp form for $\Gamma_0(N)$, and suppose that $L_E(s)$ has a zero of order $g$ at $s = 1$. Let $\chi \pmod d$ be a
real primitive Dirichlet character with $\gcd(d, N) = 1$ and $d > \exp\exp(c_1 N g^3)$, and let $\mu \in \{1, 2\}$ be chosen so
that $\chi(-N) = (-1)^{g - \mu}$, with an effectively computable constant $c_1 > 0$ independent of $g$, $N$ and $d$. Let $U$ be
Goldfeld's auxiliary prime bound and let $P(2, U)$ be the partial Euler product of Goldfeld's function $G$ at $s = 2$ over the
[primes](../../primes-primality/prime-number.md) $p \le U$. Then

$$L(1, \chi) \gg B \cdot P(2, U),$$

where $B$ is Goldfeld's main term and the implied constant is effectively computable and independent of $g$, $N$ and $d$.

## Expansion

Prove that Goldfeld's lower bound for the main term $H$ holds (Lemma 2).

Prove that Goldfeld's upper bound for the partial sums of the Dirichlet coefficients holds (Lemma 4).

Prove that Goldfeld's estimate for the sums in (24) holds (§4, Lemma 10).

Prove that Goldfeld's estimate for the sums in (24) holds (§4, Lemma 11).

## Depends on

- [Prime number](../../primes-primality/prime-number.md)

## Proof depends on

- [Goldfeld's dichotomy lemma for L(1, \chi)](goldfeld-lemma-9-alternative.md)

## Sources

- Dorian M. Goldfeld, *The class number of quadratic fields and the conjectures of Birch and Swinnerton-Dyer*, Ann. Scuola Norm. Sup. Pisa Cl. Sci. (4) 3 (1976), 623–663, Theorem 5 (§4), proved in §5, [https://www.numdam.org/item/ASNSP_1976_4_3_4_623_0/](https://www.numdam.org/item/ASNSP_1976_4_3_4_623_0/).

# Orthogonality of the binary Krawtchouk polynomials

For all natural numbers $n$, $k$ and $l$,

$$
\sum_{i=0}^{n} \binom{n}{i} K_k(i) K_l(i) = 2^{n} \binom{n}{k}\, \delta_{kl},
$$

where $K_k$ and $K_l$ are the [binary Krawtchouk polynomials](binary-krawtchouk-polynomials.md) of degrees $k$ and $l$ for words of length $n$, polynomials with rational coefficients, given by the same formula for every natural $k$, including $k > n$, and evaluated at the integers $i = 0, 1, \ldots, n$, where $K_k(i) = \sum_{j=0}^{k} (-1)^j \binom{i}{j}\binom{n-i}{k-j}$ with ordinary binomial coefficients ([Binary Krawtchouk values at weights](eval-binary-krawtchouk-nat-cast.md)); $\binom{n}{i}$ and $\binom{n}{k}$ are binomial coefficients, so that $\binom{n}{k} = 0$ for $k > n$; and $\delta_{kl}$ is $1$ if $k = l$ and $0$ otherwise. The statement includes $n = 0$ and indices $k$ and $l$ above $n$.

## Remarks

The source's claims beyond the statement above. For their Krawtchouk polynomials $K_n(x; p, N)$ of (1.10.1), Koekoek and Swarttouw give the recurrence relation (1.10.3), p. 46,

$$
-xK_n(x;p,N) = p(N-n)K_{n+1}(x;p,N) - \left[p(N-n)+n(1-p)\right]K_n(x;p,N) + n(1-p)K_{n-1}(x;p,N),
$$

and write in the Remarks of Section 1.10, p. 47: "The Krawtchouk polynomials are self-dual, which means that $K_n(x;p,N) = K_x(n;p,N)$, $n, x \in \{0, 1, 2, \ldots, N\}$."

## Sources

- Roelof Koekoek and René F. Swarttouw, *The Askey-scheme of hypergeometric orthogonal polynomials and its q-analogue*, revised version, read in the file `as98.pdf` as [archived from homepage.tudelft.nl on 23 April 2013](https://web.archive.org/web/20130423132700id_/http://homepage.tudelft.nl/11r49/documents/as98.pdf), Section 1.10: the orthogonality relation (1.10.2) and the recurrence relation (1.10.3), p. 46, and the self-duality in the Remarks, p. 47, for the Krawtchouk polynomials $K_n(x; p, N)$ of (1.10.1). In the earlier version, [arXiv:math/9602214v1](https://arxiv.org/abs/math/9602214v1) (1996), the orthogonality relation is (1.10.2), p. 38, and the recurrence relation (1.10.3) and the Remarks are on p. 39.
- F. W. J. Olver et al. (eds.), *NIST Digital Library of Mathematical Functions*, Version 1.2.8 of 2026-09-15, <https://dlmf.nist.gov/18.21>, §18.21(i), (18.21.2) (the self-duality), and <https://dlmf.nist.gov/18.22>, §18.22(i), (18.22.2) with Table 18.22.1 (the recurrence relation), for the Krawtchouk polynomials $K_n(x; p, N)$.
- F. J. MacWilliams, N. J. A. Sloane, "The Theory of Error-Correcting Codes", North-Holland (1977) (not read; unverified).
- Vladimir I. Levenshtein, "Krawtchouk polynomials and universal bounds for codes and designs in Hamming spaces", IEEE Transactions on Information Theory 41(5) (1995), 1303–1321, <https://doi.org/10.1109/18.412678> (not read; unverified).

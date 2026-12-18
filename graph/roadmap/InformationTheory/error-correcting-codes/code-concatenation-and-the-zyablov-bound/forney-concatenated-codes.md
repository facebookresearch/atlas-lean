# Forney concatenated codes

Concatenating an outer Reed–Solomon code with inner random block codes gives, for every discrete memoryless channel and rate below capacity, error probability decaying exponentially in the overall length with decoding complexity polynomial in the length.

**Theorem (Forney, 1966).** Let $W$ be a discrete memoryless channel with capacity $C > 0$ (in bits) and random-coding exponent $E_r(\cdot)$. For every rate $0 < R < C$ there exist concatenated codes, consisting of an outer Reed–Solomon code over $\mathbb{F}_{2^k}$ of length $2^k$ and an inner block code of length $n$ and rate $r$ for $W$ (total length $N = n 2^k$, with $n$ growing logarithmically in $N$), whose error probability under generalized-minimum-distance decoding satisfies

$$
P_e \le 2^{-N E_c(R) + o(N)}, \qquad E_c(R) = \max_{R \le r < C} \Bigl(1 - \frac{R}{r}\Bigr) E_r(r) > 0,
$$

and whose encoding and decoding take time polynomial in $N$ once the inner code is given. The existence of a suitable inner code follows from random coding; a deterministic polynomial-time search for the inner codebook is not part of the claim.

## Expansion

Random coding shows that some inner code of rate $r$ has error probability at most about $2^{-n E_r(r)}$; since $n = O(\log N)$, maximum-likelihood decoding of the inner code, which compares the received block with $2^{nr} = N^{O(1)}$ codewords, takes polynomial time, whereas exhaustive search over all inner codebooks would not in general. The outer Reed–Solomon code of rate $R/r$ corrects up to a $(1 - R/r)$ fraction of inner errors and erasures by GMD decoding, which uses inner reliabilities to declare erasures. The outer error probability is bounded by a Chernoff estimate over independent inner decoding failures, giving the exponent $(1 - R/r) E_r(r)$, optimized over $r$.

Key unstated prerequisites needed before this node is ready for formalization:

- Reed–Solomon codes and errors-and-erasures decoding.
- Generalized minimum distance decoding with inner reliability information.
- Gallager's random-coding exponent for the inner code.

## Depends on

- [Product distance of concatenated linear codes](concatenation-distance-product.md)
- [Reed-Solomon code](../reed-solomon-codes/code.md)
- [Gallager's coding theorem, rate form](../../channel-coding/random-coding-bound-and-gallager-s-exponent/exists-code-avg-error-le-exp-rate.md)

## Proof depends on

- [Product distance of concatenated linear codes](concatenation-distance-product.md)
- [Reed-Solomon code](../reed-solomon-codes/code.md)
- [Gallager's coding theorem, rate form](../../channel-coding/random-coding-bound-and-gallager-s-exponent/exists-code-avg-error-le-exp-rate.md)
- [Zyablov bound for explicit linear codes](zyablov-bound.md)
- [Berlekamp-Welch corrects every error of weight at most $\lfloor (n-k)/2 \rfloor$](../reed-solomon-codes/decode-encode-add.md)

## Sources

- G. D. Forney, Jr., *Concatenated Codes*, MIT Press Research Monograph 37 (1966) (Chapter 4, concatenated exponent).
- G. D. Forney, Jr., "Generalized minimum distance decoding", *IEEE Transactions on Information Theory* 12(2) (1966), 125–131, [doi:10.1109/TIT.1966.1053873](https://doi.org/10.1109/TIT.1966.1053873) (main decoding theorem).
- G. D. Forney, Jr., "Concatenated codes", *Scholarpedia* 4(2) (2009), 8374, [doi:10.4249/scholarpedia.8374](https://doi.org/10.4249/scholarpedia.8374) (curated reference: concatenated exponent and complexity).

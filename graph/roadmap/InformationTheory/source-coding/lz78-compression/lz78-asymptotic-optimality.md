# Ziv–Lempel asymptotic optimality of LZ78

The Lempel–Ziv 1978 incremental-parsing code compresses every individual infinite sequence over a finite alphabet asymptotically as well as any information-lossless finite-state encoder, and on stationary ergodic sources it attains the entropy rate.

**Theorem (Ziv–Lempel, 1978).** Let $\mathcal{A}$ be a finite alphabet with $\alpha = |\mathcal{A}| \ge 2$ and let $x = x_1 x_2 \cdots \in \mathcal{A}^{\mathbb{N}}$. For an information-lossless finite-state encoder $E$ let $L_E(x_1^n)$ be its number of output bits on input $x_1^n$. Following Ziv and Lempel, for $s \ge 1$ let $\rho_s(x_1^n) = \min_E L_E(x_1^n)/(n \log_2 \alpha)$, the minimum over information-lossless encoders with at most $s$ states (the minimizing encoder may depend on $n$), let $\rho_s(x) = \limsup_{n \to \infty} \rho_s(x_1^n)$, and let $\rho(x) = \lim_{s \to \infty} \rho_s(x)$ (a nonincreasing limit). Let $L_{\mathrm{LZ}}(x_1^n)$ be the length in bits of the LZ78 code of $x_1^n$ (incremental parsing, each phrase encoded by the index of its longest earlier prefix phrase and its last symbol). Then for every $x$,

$$
\limsup_{n \to \infty} \frac{L_{\mathrm{LZ}}(x_1^n)}{n \log_2 \alpha} \le \rho(x).
$$

Consequently, if $X_1, X_2, \ldots$ is a stationary ergodic process on $\mathcal{A}$ with entropy rate $H$ (in bits per symbol), then $\limsup_{n} L_{\mathrm{LZ}}(X_1^n)/n \le H$ almost surely, and since no lossless code beats $H$ asymptotically, $L_{\mathrm{LZ}}(X_1^n)/n \to H$ almost surely.

## Expansion

The proof compares the LZ78 phrase count $c(n)$ with every $s$-state encoder. The phrase-count bound $c(n) = O(n/\log n)$ alone does not give universality; the key additional step is the distinct-parsing (Ziv) inequality: an information-lossless $s$-state encoder must spend at least about $c(n)\log_2 c(n) - O(c(n)\log_2 s)$ bits on $x_1^n$, because the distinct phrases, grouped by the encoder states at their start and end, must receive distinct outputs. The LZ78 code length is $c(n)(\log_2 c(n) + O(1))$, so after normalization the difference vanishes. The ergodic statement follows by approximating the source with $k$-th order finite-state encoders whose rates approach $H$ almost surely, by the ergodic theorem.

Key unstated prerequisites needed before this node is ready for formalization:

- Information-lossless finite-state encoders and the finite-state compressibility $\rho(x)$ of an individual sequence.
- The Ziv inequality bounding the output length of an $s$-state lossless encoder from below by the number of distinct parse phrases.
- Entropy rate of a stationary ergodic process and the matching lossless converse.

## Depends on

- [LZ78 incremental parsing and phrase-count bound](../lz78-incremental-parsing-and-phrase-count-bound.md)
- [Information in successive observations](../../../Dynamics/ergodic-theory/entropy-of-factors-and-processes/information-in-orbit-names.md)

## Proof depends on

- [LZ78 incremental parsing and phrase-count bound](../lz78-incremental-parsing-and-phrase-count-bound.md)
- [Information in successive observations](../../../Dynamics/ergodic-theory/entropy-of-factors-and-processes/information-in-orbit-names.md)
- [The Lempel–Ziv correction term tends to zero](tendsto-phrase-count-eps.md)
- [Shannon source coding lower bound](../shannon-s-source-coding-theorem/shannon-source-coding-lower-bound.md)

## Sources

- J. Ziv and A. Lempel, "Compression of individual sequences via variable-rate coding", *IEEE Transactions on Information Theory* 24(5) (1978), 530–536, [doi:10.1109/TIT.1978.1055934](https://doi.org/10.1109/TIT.1978.1055934) (Theorems 1 and 2 and their corollaries).

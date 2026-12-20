# Deterministic coefficient estimation from field-pair queries

Encode a field $F$ of
order $2^s$ by $s$ binary coordinates through an $\mathbb F_2$-linear bijection. For every pair
of field elements $a,b$, query $f$ on the bits obtained by taking the binary dot products of the
encodings of $a^i$ and $b$, for $0\le i\lt n$, a bit being true exactly when its dot product is $0$.
Average the replies multiplied by the target parity $\chi_U$ to estimate $\widehat f(U)$. Using
$2^{2s}$ queries, the additive error is at most $(n-1)2^{-s}\sum_T|\widehat f(T)|$, with the
numerator truncated to zero when $n=0$.

## Sources

- R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 edition, Proposition 6.40, p. 157, gives deterministic coefficient estimation with error $\varepsilon$ under a spectral one-norm promise, using the small-bias construction of Theorem 6.30, p. 153. The exact bound with zero-based powers, supplied field and encoding, and the empty-input convention are proved here; no runtime is asserted.

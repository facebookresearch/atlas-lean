# Strong converse below entropy

Let $X_1,X_2,\ldots$ be independent and identically distributed on a finite alphabet with entropy $H=H(X_1)$ in bits. If $0\leq R<H$, every sequence of fixed-length binary block codes with bit budgets $m_n=\lceil nR\rceil$ has probability of decoding error tending to one as $n\to\infty$.

## Depends on

- [Fixed-length binary block codes and their error](fixed-length-binary-block-code.md)
- [Shannon entropy](../../entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/shannon-entropy.md)

## Proof depends on

- [AEP and typical sets (finite iid)](../remaining-clauses-of-aep-and-typical-sets.md)

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, Cambridge University Press, 2025, [author manuscript](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf), Remark 11.1 (correctly decoded blocks when errors need not be detected), Theorem 11.4 (positive-bit finite-block converse), Corollary 11.3 (positive rates below entropy), and §11.2, p. 218 (typical-set proof).

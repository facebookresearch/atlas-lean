# Fixing the last entry bounds the product minimum

**Lemma (Bishnoi–Clark–Potukuchi–Schmitt, Lemma 2.4).** Let $n\ge 2$ and let $a_i,b_i$ be integers with $1\le b_i\le a_i$ for $1\le i\le n$. Let $N$ and $k$ be integers with $b_n\le k\le a_n$ and $\sum_{i=1}^{n-1}b_i\le N-k\le\sum_{i=1}^{n-1}a_i$. Then

$$
m(a_1,\ldots,a_n;b_1,\ldots,b_n;N)
\le k\,m(a_1,\ldots,a_{n-1};b_1,\ldots,b_{n-1};N-k).
$$

## Proof

Take a tuple attaining the minimum for the first $n-1$ entries at sum $N-k$. Appending $k$ gives an admissible tuple of sum $N$ and multiplies the product by $k$. The full minimum cannot exceed this product.

## Depends on

- [The product minimum with lower and upper bounds](prefilled-product-minimum.md)

## Sources

- Anurag Bishnoi, Pete L. Clark, Aditya Potukuchi and John R. Schmitt, [*On Zeros of a Polynomial in a Finite Grid*](https://doi.org/10.1017/S0963548317000566), *Combinatorics, Probability and Computing* 27 (2018), 310–333. [arXiv:1508.06020v2](https://arxiv.org/abs/1508.06020v2), §2.1, Lemma 2.4 and its proof, p. 6.

# The Meixner law for geometric last-passage percolation

Fix integers $M\ge N\ge 1$ and a real parameter $0<q<1$. Write $\mathbb Z_{\ge 0}=\{0,1,2,\ldots\}$. Let $w(i,j)$, for $1\le i\le M$ and $1\le j\le N$, be independent random variables with $\mathbb P(w(i,j)=r)=(1-q)q^r$ for every $r\in\mathbb Z_{\ge 0}$. Let $\Pi_{M,N}$ be the finite nonempty set of paths from $(1,1)$ to $(M,N)$ made of $(1,0)$ and $(0,1)$ steps. Define $G(M,N)$ as the maximum over $\pi\in\Pi_{M,N}$ of $\sum_{(i,j)\in\pi}w(i,j)$, counting every visited vertex once, including the endpoints. This is a measurable nonnegative integer-valued random variable.

Set $\alpha=M-N$. For $h=(h_1,\ldots,h_N)\in\mathbb Z_{\ge 0}^N$, write

$$
W(h)=\prod_{1\le i<j\le N}(h_i-h_j)^2\prod_{i=1}^N\binom{h_i+\alpha}{h_i}q^{h_i},\qquad Z_{M,N,q}=\sum_{h\in\mathbb Z_{\ge 0}^N}W(h).
$$

The normalizer is positive and finite: a tuple with distinct entries has positive weight, and polynomial factors are summable against the product of geometric factors. For every real $t\ge 0$,

$$
\mathbb P(G(M,N)\le t)=\frac{1}{Z_{M,N,q}}\sum_{\substack{h\in\mathbb Z_{\ge 0}^N\\\max_i h_i\le t+N-1}}W(h).
$$

For $t<0$ the probability and the sum are both zero: a tuple of $N$ distinct nonnegative integers has maximum at least $N-1$. Products over no index pairs are $1$, so the formula includes $N=1$.

## Proof depends on

- Matrix Robinson–Schensted–Knuth correspondence and its first-row property, as used in §2.1: the first row has the length of the longest weakly increasing subsequence of the lower row of the lexicographically ordered two-row array.
- The semistandard tableau count from the Schur polynomial specialization at all ones (§2.1, Lemma 2.3).

## Proof outline

For a fixed integer weight array, repeat the column $(i,j)$ according to the weight at $(i,j)$ and sort the columns lexicographically. A weakly increasing subsequence of the lower row selects a chain of vertices with repetitions, and its distinct vertices extend to an up-right path. Conversely, all copies of the vertices on a path form such a subsequence. Thus the path maximum equals the length $\lambda_1$ of the first row of the common RSK shape $\lambda$. The two tableaux have entries in $\{1,\ldots,N\}$ and $\{1,\ldots,M\}$, respectively, so $\lambda$ has at most $N$ rows. Pad $\lambda$ with zeros and set $h_i=\lambda_i+N-i$ for $1\le i\le N$. The two tableau counts give the squared Vandermonde and binomial factors up to constants independent of $h$. The array probability is $(1-q)^{MN}q^{|\lambda|}$, where $|\lambda|=\sum_i\lambda_i=\sum_i h_i-N(N-1)/2$. Finally, $\lambda_1\le t$ is exactly $h_1\le t+N-1$. Symmetrizing the strictly decreasing $h_i$ gives the stated sum; tuples with repeated coordinates contribute zero.

## Sources

- Kurt Johansson, *Shape fluctuations and random matrices*, Comm. Math. Phys. 209 (2000), 437–476, [published article](https://doi.org/10.1007/s002200050027), [arXiv version](https://arxiv.org/pdf/math/9903134): §1, (1.1) and Proposition 1.3, (1.13); §2.1, Lemmas 2.1–2.3 and (2.5)–(2.7).

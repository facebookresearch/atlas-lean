# Sparse support with disjoint index sets at the Wigner cutoff

Let $Z$ have a fixed real law with $\mathbb E Z=0$, $\mathbb E Z^2=1$, and $\lim_{t\to\infty}t^4\mathbb P(|Z|\ge t)=0$. For each integer $N\ge2$, let $H_N=(h_{ij})_{1\le i,j\le N}$ be the normalized real Wigner matrix formed from independent copies $Z_{ij}$ of $Z$ for $1\le i\le j\le N$, including the diagonal, by setting $h_{ij}=N^{-1/2}Z_{\min(i,j),\max(i,j)}$. Fix $0<\epsilon<1/8$, and set $S_N=\{(i,j):1\le i,j\le N,\ |h_{ij}|>N^{-\epsilon}\}$. With probability tending to one as $N\to\infty$, the set $S_N$ has at most $N^{5\epsilon}$ ordered pairs, and any two of its pairs $(i,j)$ and $(k,\ell)$ with $\{i,j\}\ne\{k,\ell\}$ satisfy $\{i,j\}\cap\{k,\ell\}=\varnothing$.

## Depends on

- [Normalised real Wigner matrix](../../high-dimensional-probability/random-matrices/wigner-s-semicircle-law/wigner-matrix-real.md)

## Proof depends on

- [Tail mass and removed mean at the Wigner cutoff](wigner-cutoff-tail-bounds.md)

## Sources

- J. O. Lee and J. Yin, "A necessary and sufficient condition for edge universality of Wigner matrices", Duke Math. J. 163 (2014), 117–173, doi:10.1215/00127094-2414767, arXiv:1206.2251v2, §4, (4.10)–(4.12), (4.24)–(4.25), and the support-disjointness assertion following (4.25).

# Upper-edge outliers when the fourth-power tail condition fails

Let $Z$ be a real random variable with $\mathbb E Z=0$ and $\mathbb E Z^2=1$, with the same law in every dimension. For each integer $N\ge2$, form a normalized real Wigner matrix $H_N$ by taking independent copies $Z_{ij}$ of $Z$ for $1\le i\le j\le N$, including the diagonal, and setting $(H_N)_{ij}=N^{-1/2}Z_{\min(i,j),\max(i,j)}$ for all $1\le i,j\le N$. Write $\lambda_{\max}(H_N)$ for its largest eigenvalue. If $\limsup_{t\to\infty}t^4\mathbb P(|Z|\ge t)>0$, then

$$
\limsup_{N\to\infty}\mathbb P\bigl(\lambda_{\max}(H_N)\ge3\bigr)>0.
$$

## Depends on

- [Normalised real Wigner matrix](../../high-dimensional-probability/random-matrices/wigner-s-semicircle-law/wigner-matrix-real.md)

## Proof depends on

- [Two-coordinate lower bound for the largest eigenvalue](two-coordinate-edge-lower-bound.md)
- [A moving cutoff for an IID maximum](../../distributions/distribution-functions/extreme-value-distributions/maxima-tail-criterion.md)

## Sources

- J. O. Lee and J. Yin, "A necessary and sufficient condition for edge universality of Wigner matrices", Duke Math. J. 163 (2014), 117–173, doi:10.1215/00127094-2414767, arXiv:1206.2251v2, Theorem 1.2, (1.6), and §4, (4.1)–(4.8).

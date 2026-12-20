# Sharp tail criterion for the real Wigner upper edge

Let $Z$ be a real random variable with $\mathbb E Z=0$ and $\mathbb E Z^2=1$. For each $N\ge1$, take independent copies $Z_{ij}$ of $Z$ for $1\le i\le j\le N$, including the diagonal. Form the [normalised real Wigner matrix](../../high-dimensional-probability/random-matrices/wigner-s-semicircle-law/wigner-matrix-real.md) $H_N$ with entries $N^{-1/2}Z_{\min(i,j),\max(i,j)}$. Write $\lambda_{\max}(H_N)$ for its largest eigenvalue and $F_1$ for the real Tracy–Widom distribution.

Then

$$
N^{2/3}\bigl(\lambda_{\max}(H_N)-2\bigr)\ \xrightarrow{\mathrm{law}}\ F_1
\quad\Longleftrightarrow\quad
\lim_{t\to\infty} t^4\,\mathbb P(|Z|\ge t)=0.
$$

This is convergence in distribution, not an almost-sure assertion about a coupling of the matrices across dimensions. The entry law is fixed as $N$ varies.

## Depends on

- [Normalised real Wigner matrix](../../high-dimensional-probability/random-matrices/wigner-s-semicircle-law/wigner-matrix-real.md)
- [Johnstone's Tracy–Widom limit](../../high-dimensional-probability/random-matrices/johnstone-largest-eigenvalue-tracy-widom.md), for the definition of $F_1$.

## Proof depends on

The sharp-tail comparison for sufficiency and the necessity argument for large entries are separate proof steps. An entry law that meets only the fourth-power tail condition need not satisfy the subexponential hypothesis of the Gaussian comparison theorem.

## Expansion

Separate the sharp-tail comparison to the Gaussian edge law from the converse. Keep the diagonal convention and the fixed entry law explicit in both directions.

## Sources

- J. O. Lee and J. Yin, *A necessary and sufficient condition for edge universality of Wigner matrices*, Duke Math. J. 163 (2014), 117–173, [DOI](https://doi.org/10.1215/00127094-2414767).
- S. Diaconu, *More limiting distributions for eigenvalues of Wigner matrices*, Ann. Probab. 51 (2023), 774–804, §1, pp. 774–775, [journal PDF](https://projecteuclid.org/journalArticle/Download?urlId=10.1214%2F22-AOP1614). This introduction states the Lee–Yin equivalence for the real-symmetric model above; Diaconu's Theorem 1 concerns a different tail regime.

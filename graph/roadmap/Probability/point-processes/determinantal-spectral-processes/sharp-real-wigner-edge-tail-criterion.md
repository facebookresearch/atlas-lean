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
- [Upper-edge outliers when the fourth-power tail condition fails](wigner-heavy-tail-edge-outliers.md)
- [Tail mass and removed mean at the Wigner cutoff](wigner-cutoff-tail-bounds.md)
- [Sparse support with disjoint index sets at the Wigner cutoff](wigner-cutoff-sparse-support.md)

## Expansion

For the converse, the positive limsup probability of an eigenvalue at least 3 rules out tightness of the centered and scaled largest eigenvalue. Treat sufficiency separately, keeping the same fixed entry law on and off the diagonal. The cutoff estimates and disjoint support control the locations of the removed entries. The remaining steps are to construct the centered, variance-normalized truncated ensemble and verify its moment bounds; obtain its comparison with the Gaussian orthogonal ensemble via bounded-support rigidity and Green function estimates; and transfer the comparison back by controlling the centering shift, capping the sparse correction without changing it with probability tending to one, and proving that reinserting it shifts the largest eigenvalue by $o(N^{-2/3})$ in probability. The Gaussian upper-edge limit identifies the resulting law as $F_1$. A comparison requiring subexponential tails on the original entries does not supply the sharp-tail step.

## Sources

- J. O. Lee and J. Yin, *A necessary and sufficient condition for edge universality of Wigner matrices*, Duke Math. J. 163 (2014), 117–173, [DOI](https://doi.org/10.1215/00127094-2414767).
- S. Diaconu, *More limiting distributions for eigenvalues of Wigner matrices*, Ann. Probab. 51 (2023), 774–804, §1, pp. 774–775, [journal PDF](https://projecteuclid.org/journalArticle/Download?urlId=10.1214%2F22-AOP1614). This introduction states the Lee–Yin equivalence for the real-symmetric model above; Diaconu's Theorem 1 concerns a different tail regime.

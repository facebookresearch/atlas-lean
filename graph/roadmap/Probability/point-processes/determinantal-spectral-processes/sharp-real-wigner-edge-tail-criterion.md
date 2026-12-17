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

- Prove that if $t^4 \mathbb P(|Z| \ge t)$ does not tend to $0$, then there are $c_1 \in (0, 1/2)$ and $r_k \to \infty$ with $\mathbb P(|Z| \ge r_k) \ge c_1 r_k^{-4}$ (Lee and Yin, 2012, arXiv:1206.2251v2, proof of Theorem 1.2, necessary condition, Eq. (4.1), p. 11).
- Prove that if some off-diagonal entry has $|h_{ij}| \ge 4$ while $|h_{ii}| < 1$ and $|h_{jj}| < 1$, then $\lambda_{\max}(H_N) \ge 3$ (Lee and Yin, 2012, arXiv:1206.2251v2, Eqs. (4.2)–(4.4), p. 11).
- Prove that for every $N \in \{\lfloor (r_k/4)^2 \rfloor : k \in \mathbb N\}$ with $N \ge 2\,\mathbb E Z^2$ that event has probability at least a constant $c_0 > 0$ independent of $N$ (Lee and Yin, 2012, arXiv:1206.2251v2, Eqs. (4.5)–(4.8), pp. 11–12).
- Prove that under the tail condition, for a fixed sufficiently small $0<\epsilon<1/12$, with $\alpha = \mathbb P(|Z| > N^{1/2 - \epsilon})$ and $\beta = \mathbb E[Z\, \mathbf 1\{|Z| > N^{1/2 - \epsilon}\}]$, one has $\alpha \le \delta N^{-2 + 4\epsilon}$ and $|\beta| \le \delta N^{-3/2 + 3\epsilon}$ for every $\delta > 0$ and large $N$ (Lee and Yin, 2012, arXiv:1206.2251v2, proof of Theorem 1.2, sufficient condition, Eqs. (4.10)–(4.13), p. 12).
- Put $b_N=N^{1/2-\epsilon}$. Independently sample symmetric arrays $S,L,C$ with independent upper triangles: $S$ and $L$ have the laws of $Z$ conditional on $|Z|\le b_N$ and $|Z|>b_N$, respectively, and $C$ is a Bernoulli mask of mean $\alpha$. When $\alpha=0$ omit the large component. In distribution, $H_N=N^{-1/2}(S+C\odot(L-S))$, where $\odot$ denotes entrywise multiplication (Lee and Yin, Eqs. (4.14)–(4.17)).
- Centre the small entries by $m=\mathbb E S_{12}=-\beta/(1-\alpha)$ and put $\sigma^2=\operatorname{Var}(S_{12})$. Show that $\sigma^2=1+O(N^{-1+2\epsilon})$ and the centred entries before Wigner scaling have bounded absolute third moment and fourth moment $O(\log N)$. Use $H^S=(S-m\mathbf 1\mathbf 1^\top)/(\sigma\sqrt N)$ for comparison, where $\mathbf 1$ is the all-ones vector (Lee and Yin, Eqs. (4.18)–(4.19)).
- Prove that if $H$ is a generalized symmetric Wigner matrix with $\mathbb E|h_{ii}|^2 \le C_1/N$, $\mathbb E|h_{ij}|^2 = 1/N$, $\mathbb E|h_{ij}|^3 \le C_1 N^{-3/2}$ and $\mathbb E|h_{ij}|^4 \le C_1 (\log N) N^{-2}$ for $i < j$, satisfying the bounded support condition with $q = N^\phi$ for some $\phi > 0$, then with high probability $|\lambda_j - \gamma_j| \le \varphi^C [\min(j, N - j + 1)]^{-1/3} N^{-2/3}$ for all $j$ and $\sup_{|E| \le 5} |n(E) - n_{sc}(E)| \le \varphi^C N^{-1}$ (Lee and Yin, 2012, arXiv:1206.2251v2, Theorem 3.6, p. 8, and its proof, pp. 17–18).
- Separate the spectral domain of the local law in Lee and Yin, Theorem 3.6, from the smaller imaginary part used to smooth the edge count. On the former, use the rigidity, counting and Stieltjes-transform estimates with the hypotheses of that theorem. For the latter, use the Green-function comparison of the smoothed observables in Lemma 5.6, Eqs. (5.12)–(5.15) and (5.24), with energies within $N^{-2/3+\eta_0}$ of $2$ and imaginary part $N^{-2/3-\eta_0}$ for a sufficiently small comparison parameter $\eta_0>0$. Do not assume the local law down to this smoothing scale.
- Apply the edge comparison to the normalized small matrix and GOE under Theorem 3.7, with errors tending to zero in both the argument and probability of the distribution functions. Take the GOE limit for every fixed real threshold (Lee and Yin, pp. 18–19).
- Set $E=N^{-1/2}C\odot(L-S)$. The mask is independent of the small matrix; the difference $E$ need not be. When $\alpha=0$, set $E=0$. Show that with probability $1-o(1)$ the exceptional entries occupy disjoint off-diagonal pairs or singleton diagonal sites, with rank at most $N^{5\epsilon}$ and entry magnitudes at most $3/4$. On this event the block structure controls the operator norm. Also bound the centring and rescaling error $\|H_N-(H^S+E)\|$ in this coupling by $O(N^{-1+4\epsilon})$ with probability $1-o(1)$, using the small-matrix norm bound (Lee and Yin, Eqs. (4.21)–(4.25)).
- Write $E=VDV^*$ using only orthonormal eigenvectors with **nonzero** eigenvalues. For $\mu$ outside the spectrum of $H^S$, the matrix determinant lemma gives the eigenvalue condition $\det(V^*G^S(\mu)V+D^{-1})=0$ with $G^S(\mu)=(H^S-\mu I)^{-1}$. If $E=0$, no new eigenvalue occurs (Lee and Yin, Eq. (4.32)).
- Establish the $N^{-3/4}$ edge stability estimate with probability $1-o(1)$ for this coupled, disjoint-block perturbation only (Lee and Yin, claim (4.26), pp. 13–15). Rank and entry bounds alone would not suffice: a three-by-three block filled with $3/4$ has eigenvalue $9/4$.

## Sources

- J. O. Lee and J. Yin, *A necessary and sufficient condition for edge universality of Wigner matrices*, Duke Math. J. 163 (2014), 117–173, [DOI](https://doi.org/10.1215/00127094-2414767).
- S. Diaconu, *More limiting distributions for eigenvalues of Wigner matrices*, Ann. Probab. 51 (2023), 774–804, §1, pp. 774–775, [journal PDF](https://projecteuclid.org/journalArticle/Download?urlId=10.1214%2F22-AOP1614). This introduction states the Lee–Yin equivalence for the real-symmetric model above; Diaconu's Theorem 1 concerns a different tail regime.
- arXiv:1206.2251v2 (2012), read; published as J. O. Lee and J. Yin, *Duke Mathematical Journal* 163 (2014), 117–173. The step locators follow this version.

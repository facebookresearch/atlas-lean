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

- Prove that if $t^4 \mathbb P(|Z| \ge t)$ does not tend to $0$, then there are $c_1 \in (0, 1/2)$ and $r_k \to \infty$ with $\mathbb P(|Z| \ge r_k) \ge c_1 r_k^{-4}$ (Lee and Yin, 2012, arXiv:1206.2251v2, proof of Theorem 1.2, necessary condition, Eq. (4.1), p. 11).
- Prove that if some off-diagonal entry has $|h_{ij}| \ge 4$ while $|h_{ii}| < 1$ and $|h_{jj}| < 1$, then $\lambda_{\max}(H_N) \ge 3$ (Lee and Yin, 2012, arXiv:1206.2251v2, Eqs. (4.2)–(4.4), p. 11).
- Prove that for every $N \in \{\lfloor (r_k/4)^2 \rfloor : k \in \mathbb N\}$ with $N \ge 2\,\mathbb E Z^2$ that event has probability at least a constant $c_0 > 0$ independent of $N$ (Lee and Yin, 2012, arXiv:1206.2251v2, Eqs. (4.5)–(4.8), pp. 11–12).
- Prove that under the tail condition, with $\alpha = \mathbb P(|Z| > N^{1/2 - \epsilon})$ and $\beta = \mathbb E[Z\, \mathbf 1\{|Z| > N^{1/2 - \epsilon}\}]$, one has $\alpha \le \delta N^{-2 + 4\epsilon}$ and $|\beta| \le \delta N^{-3/2 + 3\epsilon}$ for every $\delta > 0$ and large $N$ (Lee and Yin, 2012, arXiv:1206.2251v2, proof of Theorem 1.2, sufficient condition, Eqs. (4.10)–(4.13), p. 12).
- Prove that $H_N$ has the law of $H^S(1 - H^C) + H^L H^C$ up to a deterministic matrix of norm at most $N^{-1 + 4\epsilon}$, where $H^S$ and $H^L$ have the truncated small and large parts of the entry law and $H^C$ has Bernoulli entries of mean $\alpha$ (stated without proof in Lee and Yin, 2012, arXiv:1206.2251v2, Eqs. (4.14)–(4.17), pp. 12–13).
- Prove that the small part has centred entries with variance $1 - O(N^{-1 + 2\epsilon})$, bounded third moment and fourth moment $O(\log N)$ (Lee and Yin, 2012, arXiv:1206.2251v2, Eqs. (4.18)–(4.19), p. 13).
- Prove that if $H$ is a generalized symmetric Wigner matrix with $\mathbb E|h_{ii}|^2 \le C_1/N$, $\mathbb E|h_{ij}|^2 = 1/N$, $\mathbb E|h_{ij}|^3 \le C_1 N^{-3/2}$ and $\mathbb E|h_{ij}|^4 \le C_1 (\log N) N^{-2}$ for $i < j$, satisfying the bounded support condition with $q = N^\phi$ for some $\phi > 0$, then with high probability $|\lambda_j - \gamma_j| \le \varphi^C [\min(j, N - j + 1)]^{-1/3} N^{-2/3}$ for all $j$ and $\sup_{|E| \le 5} |n(E) - n_{sc}(E)| \le \varphi^C N^{-1}$ (stated without proof in Lee and Yin, 2012, arXiv:1206.2251v2, Theorem 3.6, p. 8, and its proof, pp. 17–18).
- Prove that if two generalized Wigner matrices $H^w, H^v$ each satisfy with high probability the rigidity bounds of Theorem 3.6, the local law $\max_{z} |m(z) - m_{sc}(z)| \le \varphi^C (N\eta)^{-1}$ on the spectral domain, $|N^{2/3}(\lambda_N - 2)| \le \varphi^C$, and at most $\varphi^{2C}$ eigenvalues in $[2 - 2\varphi^C N^{-2/3}, 2 + 2\varphi^C N^{-2/3}]$, and if for every $F$ with $\sup_x |F^{(\alpha)}(x)| (1 + |x|)^{-C_1} \le C_1$ ($\alpha = 1, 2, 3$) the expectations of $F(\eta^2 \sum_{i,j} G_{ij} \overline{G_{ij}}(E + i\eta))$ and of $F(N \int_{E_1}^{E_2} \operatorname{Im} m(y + i\eta)\, dy)$ for the two matrices differ by at most $N^{-\phi + C\epsilon}$ whenever $E, E_1, E_2$ lie within $N^{-2/3 + \epsilon}$ of $2$ and $\eta = N^{-2/3 - \epsilon}$, then for some $\delta > 0$ and every $s > 0$, $\mathbb P^w(N^{2/3}(\lambda_N - 2) \le s - N^{-\delta}) - N^{-\delta} \le \mathbb P^v(N^{2/3}(\lambda_N - 2) \le s) \le \mathbb P^w(N^{2/3}(\lambda_N - 2) \le s + N^{-\delta}) + N^{-\delta}$ (stated without proof in Lee and Yin, 2012, arXiv:1206.2251v2, Lemma 5.6 with Eqs. (5.12)–(5.15) and (5.24), pp. 17–18).
- Prove that such a matrix has the GOE distribution of $N^{2/3}(\lambda_{\max} - 2)$ up to shifts of $N^{-\delta}$ in the argument and in the probability (Lee and Yin, 2012, arXiv:1206.2251v2, Theorem 3.7, p. 8, and its proof, pp. 18–19).
- Prove that, up to an event of probability $o(1)$, $\lambda_{\max}(H_N)$ equals the largest eigenvalue of $H^S + E$ up to $O(N^{-1 + 4\epsilon})$, where $E$ has entries of size at most $3/4$ and rank at most $N^{5\epsilon}$ (stated without proof in Lee and Yin, 2012, arXiv:1206.2251v2, Eqs. (4.21)–(4.25), p. 13).
- Prove that if $E = V D V^*$ and $\mu$ is an eigenvalue of $H^S + E$ but not of $H^S$, then $\det(V^* G^S(\mu) V + D^{-1}) = 0$, where $G^S(\mu) = (H^S - \mu)^{-1}$ (used without proof in Lee and Yin, 2012, arXiv:1206.2251v2, Eq. (4.32), p. 14, citing Knowles and Yin, 2011).
- Prove that the largest eigenvalues of $H^S$ and $H^S + E$ differ by at most $N^{-3/4}$ with probability $1 - o(1)$ (Lee and Yin, 2012, arXiv:1206.2251v2, claim (4.26) and its proof, pp. 13–15).

## Sources

- J. O. Lee and J. Yin, *A necessary and sufficient condition for edge universality of Wigner matrices*, Duke Math. J. 163 (2014), 117–173, [DOI](https://doi.org/10.1215/00127094-2414767).
- S. Diaconu, *More limiting distributions for eigenvalues of Wigner matrices*, Ann. Probab. 51 (2023), 774–804, §1, pp. 774–775, [journal PDF](https://projecteuclid.org/journalArticle/Download?urlId=10.1214%2F22-AOP1614). This introduction states the Lee–Yin equivalence for the real-symmetric model above; Diaconu's Theorem 1 concerns a different tail regime.
- arXiv:1206.2251v2 (2012), read; published as J. O. Lee and J. Yin, *Duke Mathematical Journal* 163 (2014), 117–173. The step locators follow this version.

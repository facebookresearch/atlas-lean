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
- Centre the small entries by $m=\mathbb E S_{12}=-\beta/(1-\alpha)$ and put $\sigma^2=\operatorname{Var}(S_{12})$. Show that $0\le1-\sigma^2=O(N^{-1+2\epsilon})$ and that the centred entries before Wigner scaling have bounded absolute third moment and fourth moment $O(\log N)$. Use $H^S=(S-m\mathbf 1\mathbf 1^\top)/(\sigma\sqrt N)$ for comparison, where $\mathbf 1$ is the all-ones vector (Lee and Yin, Eqs. (4.18)–(4.19)).
- Centre the large entries by the same $m$: put $S^\circ=S-m\mathbf 1\mathbf 1^\top$ and $L^\circ=L-m\mathbf 1\mathbf 1^\top$. In distribution $H_N=N^{-1/2}\bigl(S^\circ+C\odot(L^\circ-S^\circ)\bigr)+N^{-1/2}m\mathbf 1\mathbf 1^\top$. The last matrix is deterministic, and by the bound on $\beta$ its norm is $\sqrt N\,|m|\le N^{-1+4\epsilon}$ for large $N$. When $\alpha=0$, also $m=0$, and only $S$ occurs. Keep this correction apart from the random error that comes from dividing by $\sigma$ (Lee and Yin, Eqs. (4.16)–(4.17)).
- Prove that if $H$ is a generalized symmetric Wigner matrix with $\mathbb E|h_{ii}|^2 \le C_1/N$, $\mathbb E|h_{ij}|^2 = 1/N$, $\mathbb E|h_{ij}|^3 \le C_1 N^{-3/2}$ and $\mathbb E|h_{ij}|^4 \le C_1 (\log N) N^{-2}$ for $i < j$, satisfying the bounded support condition with $q = N^\phi$ for some $\phi > 0$, then with high probability $|\lambda_j - \gamma_j| \le \varphi^C [\min(j, N - j + 1)]^{-1/3} N^{-2/3}$ for all $j$ and $\sup_{|E| \le 5} |n(E) - n_{sc}(E)| \le \varphi^C N^{-1}$ (Lee and Yin, 2012, arXiv:1206.2251v2, Theorem 3.6, p. 8, and its proof, pp. 17–18).
- Separate the spectral domain of the local law in Lee and Yin, Theorem 3.6, from the smaller imaginary part used to smooth the edge count. On the former, use the rigidity, counting and Stieltjes-transform estimates with the hypotheses of that theorem. For the latter, use the Green-function comparison of the smoothed observables in Lemma 5.6, Eqs. (5.12)–(5.15) and (5.24), with energies within $N^{-2/3+\eta_0}$ of $2$ and imaginary part $N^{-2/3-\eta_0}$ for a sufficiently small comparison parameter $\eta_0>0$. Do not assume the local law down to this smoothing scale.
- Prove the comparison with its rates. Let $H^{\mathbf w}$ and $H^{\mathbf v}$ be two generalized symmetric Wigner matrices, and let $\phi>0$. For either matrix $H$ write $G(z)=(H-zI)^{-1}$ and $m_H(z)=N^{-1}\operatorname{Tr}G(z)$, and let $m_{sc}$ be the Stieltjes transform of the semicircle law. Here and above, $\varphi=(\log N)^{\log\log N}$, and an event has high probability if its probability is at least $1-N^Ae^{-a\varphi}$ for some constants $a,A>0$ and all large $N$. Suppose that, for some constant $C$, each matrix satisfies with high probability the rigidity and counting estimates above, $|m_H(z)-m_{sc}(z)|\le\varphi^C/(N\operatorname{Im}z)$ on the spectral domain used for Theorem 3.6, and $|N^{2/3}(\lambda_{\max}(H)-2)|\le\varphi^C$, and has at most $\varphi^{2C}$ eigenvalues in $[2-2\varphi^CN^{-2/3},\,2+2\varphi^CN^{-2/3}]$. Suppose also that, for every $C_1>0$, there is a constant $C'$ such that the following holds for all sufficiently small $\eta_0>0$ with $C'\eta_0<\phi$. Put $\eta=N^{-2/3-\eta_0}$, let $E,E_1,E_2$ lie within $N^{-2/3+\eta_0}$ of $2$, and let $f:\mathbb R\to\mathbb R$ satisfy $\sup_x|f^{(k)}(x)|(1+|x|)^{-C_1}\le C_1$ for $k=1,2,3$. Then the expectations of

    $$f\Bigl(\eta^2\sum_{i,j}|G_{ij}(E+i\eta)|^2\Bigr)\qquad\text{and}\qquad f\Bigl(N\int_{E_1}^{E_2}\operatorname{Im}m_H(y+i\eta)\,dy\Bigr)$$

    for the two matrices differ by at most $N^{-\phi+C'\eta_0}$. Write $P_{\mathbf w}(s)$ and $P_{\mathbf v}(s)$ for the probability that $N^{2/3}(\lambda_{\max}-2)\le s$ under the two laws. Prove that there is a $\delta>0$ such that, with $d=N^{-\delta}$, for all large $N$ and every $s>0$,

    $$P_{\mathbf w}(s-d)-d\ \le\ P_{\mathbf v}(s)\ \le\ P_{\mathbf w}(s+d)+d$$

    (Lee and Yin, 2012, arXiv:1206.2251v2, Lemma 5.6, p. 18, with Eqs. (5.12)–(5.15) and (5.24)–(5.27)).
- Prove the comparison with the GOE for the whole class. Let $H^{\mathbf w}$ be the GOE and let $H^{\mathbf v}$ be any generalized symmetric Wigner matrix that satisfies the moment bounds and the bounded support condition stated above for Theorem 3.6. Prove that the last display then holds for all large $N$ and every real $s$, again with $d=N^{-\delta}$ for some $\delta>0$ (Lee and Yin, Theorem 3.7, p. 8, and its proof, pp. 18–19).
- Verify these hypotheses for the normalized small matrix $H^S$ and apply the comparison to it. The errors in the argument and in the probability are then of polynomial size. Only then take the GOE limit for every fixed real threshold (Lee and Yin, Eq. (4.20), p. 13).
- Set $E=N^{-1/2}C\odot(L-S)$. The mask is independent of the small matrix; the difference $E$ need not be. When $\alpha=0$, set $E=0$. Show that with probability $1-o(1)$ the exceptional entries occupy disjoint off-diagonal pairs or singleton diagonal sites, with rank at most $N^{5\epsilon}$ and entry magnitudes at most $3/4$. On this event the block structure controls the operator norm. Also bound the centring and rescaling error $\|H_N-(H^S+E)\|$ in this coupling by $O(N^{-1+4\epsilon})$ with probability $1-o(1)$, using the small-matrix norm bound (Lee and Yin, Eqs. (4.21)–(4.25)).
- Write $E=VDV^*$ using only orthonormal eigenvectors with **nonzero** eigenvalues. For $\mu$ outside the spectrum of $H^S$, the matrix determinant lemma gives the eigenvalue condition $\det(V^*G^S(\mu)V+D^{-1})=0$ with $G^S(\mu)=(H^S-\mu I)^{-1}$. If $E=0$, no new eigenvalue occurs (Lee and Yin, Eq. (4.32)).
- Establish the $N^{-3/4}$ edge stability estimate with probability $1-o(1)$ for this coupled, disjoint-block perturbation only (Lee and Yin, claim (4.26), pp. 13–15). Rank and entry bounds alone would not suffice: a three-by-three block filled with $3/4$ has eigenvalue $9/4$.

## Sources

- J. O. Lee and J. Yin, *A necessary and sufficient condition for edge universality of Wigner matrices*, Duke Math. J. 163 (2014), 117–173, [DOI](https://doi.org/10.1215/00127094-2414767).
- S. Diaconu, *More limiting distributions for eigenvalues of Wigner matrices*, Ann. Probab. 51 (2023), 774–804, §1, pp. 774–775, [journal PDF](https://projecteuclid.org/journalArticle/Download?urlId=10.1214%2F22-AOP1614). This introduction states the Lee–Yin equivalence for the real-symmetric model above; Diaconu's Theorem 1 concerns a different tail regime.
- arXiv:1206.2251v2 (2012), read; published as J. O. Lee and J. Yin, *Duke Mathematical Journal* 163 (2014), 117–173. The step locators follow this version.

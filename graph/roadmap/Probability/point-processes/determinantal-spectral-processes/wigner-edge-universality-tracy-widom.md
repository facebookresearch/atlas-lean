# Edge universality for Wigner matrices (Tracy–Widom $F_1$ and $F_2$)

For any real symmetric or complex Hermitian Wigner matrix with independent entries having mean $0$, variance $1$, and uniformly subexponential tails (or i.i.d. entries with finite fourth moment), $N^{2/3}(\lambda_{\max} - 2)$ converges in law to $F_1$ or $F_2$.

Let $H_N = N^{-1/2} (X_{ij})_{1 \le i, j \le N}$ be a real symmetric ($\beta = 1$) or complex Hermitian ($\beta = 2$) Wigner matrix whose upper-triangular entries are independent with $\mathbb{E}[X_{ij}] = 0$, $\mathbb{E}[|X_{ij}|^2] = 1$ ($i < j$; for $\beta = 2$, $\operatorname{Re} X_{ij}$ and $\operatorname{Im} X_{ij}$ each have variance $1/2$ and $\mathbb{E}[\operatorname{Re} X_{ij} \operatorname{Im} X_{ij}] = 0$), and uniformly subexponential tails $\mathbb{P}(|X_{ij}| > t) \le C e^{-c t^\alpha}$ for some $C, c, \alpha > 0$ (in fact, Lee–Yin show that $\lim_{t \to \infty} t^4 \mathbb{P}(|X_{12}| > t) = 0$ is necessary and sufficient for i.i.d. entries). Then for every $s \in \mathbb{R}$,

$$
\lim_{N \to \infty} \mathbb{P}\Bigl(N^{2/3}\bigl(\lambda_{\max}(H_N) - 2\bigr) \le s\Bigr) = F_\beta(s),
$$

with $F_1$ for real symmetric and $F_2$ for complex Hermitian ensembles, matching GOE and GUE.

## Depends on

- [Normalised real Wigner matrix](../../high-dimensional-probability/wigner-s-semicircle-law/wigner-matrix-real.md)
- [Johnstone's Tracy–Widom limit](../../high-dimensional-probability/johnstone-largest-eigenvalue-tracy-widom.md)
- [Tracy–Widom edge scaling limit for the Gaussian unitary ensemble](gue-edge-scaling-tracy-widom-limit.md)

## Proof depends on

- [Wigner's semicircle law via the Stieltjes transform and Schur complement](../../high-dimensional-probability/wigner-s-semicircle-law/spectral-laws-and-dyson-bm/semicircle-law-via-stieltjes-transform.md)
- [Strong well-posedness and non-collision of Dyson Brownian motion](../../high-dimensional-probability/wigner-s-semicircle-law/spectral-laws-and-dyson-bm/dyson-non-collision-and-matrix-brownian-motion.md)
- [Eigenvalues of matrix Brownian motion follow Dyson Brownian motion](../../high-dimensional-probability/wigner-s-semicircle-law/spectral-laws-and-dyson-bm/dyson-brownian-motion-of-matrix-eigenvalues.md)
- [Tracy–Widom edge scaling limit for the Gaussian unitary ensemble](gue-edge-scaling-tracy-widom-limit.md)

## Expansion

Decompose Wigner edge universality into three frontier building blocks following Erdős–Yau–Yin / Tao–Vu:
1. **Isotropic local semicircle law and edge rigidity:** prove that the resolvent entries $(H_N - zI)_{ij}$ concentrate around $m_{\mathrm{sc}}(z)\delta_{ij}$ down to optimal scales $\operatorname{Im} z \gg N^{-1}$ and obtain eigenvalue rigidity $|\lambda_k - \gamma_k| \le N^{-2/3 + \varepsilon} \hat{k}^{-1/3}$ where $\hat{k} = \min(k, N+1-k)$.
2. **Green function comparison at the edge:** compare expectations of smooth test functions of $\operatorname{Im} \operatorname{tr}((H_N - zI)^{-1})$ between $H_N$ and a matching-four-moment Gaussian-divisible matrix via Lindeberg entry swapping.
3. **Local relaxation of Dyson Brownian motion at the edge:** establish fast convergence ($t \gg N^{-1/3}$) of edge eigenvalue gaps of $H_N + \sqrt{t}\, G_N$ to the Airy point process.

## Sources

- A. Soshnikov, *Universality at the edge of the spectrum in Wigner random matrices*, Comm. Math. Phys. 207 (1999), 697–733, [Springer](https://doi.org/10.1007/s002200050743).
- L. Erdős, H.-T. Yau, and J. Yin, *Rigidity of eigenvalues of generalized Wigner matrices*, Adv. Math. 229 (2012), 1435–1515, [DOI](https://doi.org/10.1016/j.aim.2011.12.010).
- J. O. Lee and J. Yin, *A necessary and sufficient condition for edge universality of Wigner matrices*, Duke Math. J. 163 (2014), 117–173, [Project Euclid](https://doi.org/10.1215/00127094-2414767).

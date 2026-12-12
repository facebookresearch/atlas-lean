# Resolvent form of the 2D stochastic Burgers second-chaos vector at the optimal truncation depth

This is the statement that the following holds in the notation of the [parameter page](parameters-and-comparison-operators-of-the-2d-burgers-iteration.md). For every $\delta\in(0,1)$ there is a constant $C=C(|\mathfrak w|)$ such that, for all $N\in\mathbb N$ and all sufficiently small $\lambda>0$, with $\mathfrak n^N$ the second-chaos vector defined on the [parameter page](parameters-and-comparison-operators-of-the-2d-burgers-iteration.md) (the source's (3.2)) and $\mathcal L^N$ the generator,

$$\frac1C\bigl(\log\log\log(1+\lambda^{-1})\bigr)^{-3-\delta}\bigl(\log(1+\lambda^{-1})\bigr)^{2/3}\le\bigl\langle\mathfrak n^N,(\lambda N^2-\mathcal L^N)^{-1}\mathfrak n^N\bigr\rangle\le C\bigl(\log\log\log(1+\lambda^{-1})\bigr)^{3+\delta}\bigl(\log(1+\lambda^{-1})\bigr)^{2/3}.$$

The notation, including how the source's Laplace variable $\lambda$ and vector $\mathfrak w$ correspond to the folder's $\mu$ and $\lambda\mathfrak w$, is that of the [parameter page](parameters-and-comparison-operators-of-the-2d-burgers-iteration.md). Since $\log(1+\lambda^{-1})\sim|\log\lambda|$ as $\lambda\downarrow0$ and $D^N(\lambda)=\lambda^{-2}+\lambda^{-2}|\mathfrak w|^2\langle\mathfrak n^N,(\lambda N^2-\mathcal L^N)^{-1}\mathfrak n^N\rangle$ by the Green–Kubo resolvent identity of the source's Proposition 3.1, this gives, after taking $\limsup$ and $\liminf$ in $N$, the theorem of the [statement page](log-t-two-thirds-superdiffusivity-of-2d-burgers-statement.md). These are the estimates in the proof of Theorem 1.1 (§5) of G. De Gaspari and L. A. Haunschmid-Sibitz, [*$(\log t)^{2/3}$-superdiffusivity for the 2d stochastic Burgers equation*](https://doi.org/10.1214/24-EJP1249), Electron. J. Probab. 29 (2024), 1–34, read in [arXiv:2404.07728v2](https://arxiv.org/abs/2404.07728v2) (2 December 2024), whose numbering is used; the published numbering and text were not checked.

## Depends on

- [Green–Kubo bulk diffusivity and Laplace-transform resolvent identity](bulk-diffusivity-and-green-kubo-resolvent-representation.md)
- [Wiener–Itô Fock-space decomposition of the 2D Burgers and AKPZ generators](fock-space-generator-decomposition.md)
- [Parameters, operators and comparison operators of the 2D stochastic Burgers iteration](parameters-and-comparison-operators-of-the-2d-burgers-iteration.md)

## Proof depends on

- [Iterative bounds for the recursion operators of the 2D stochastic Burgers resolvent](iterative-bounds-for-the-2d-burgers-recursion-operators.md)
- [Recursion operators of the truncated 2D stochastic Burgers resolvent](recursion-operators-of-the-truncated-2d-burgers-resolvent.md)
- [Finite-chaos truncated generator and alternating continued-fraction resolvent bounds](truncated-generator-resolvent-and-recursive-bounds.md)
- By the alternating bounds of the truncated-generator page (the source's Lemma 3.2, first proved as Lemma 2.1 of Landim, Quastel, Salmhofer and Yau, *Superdiffusivity of asymmetric exclusion process in dimensions one and two*, Comm. Math. Phys. 244 (2004), 455–481) and the identification of the truncated resolvent with the recursion operators, $\langle\mathfrak n^N,(\lambda N^2-\mathcal L^N)^{-1}\mathfrak n^N\rangle$ is at most $\langle\mathfrak n^N,((\lambda N^2-\mathcal L_0)+\mathcal H_{2k+2})^{-1}\mathfrak n^N\rangle$ and at least $\langle\mathfrak n^N,((\lambda N^2-\mathcal L_0)+\mathcal H_{2k+1})^{-1}\mathfrak n^N\rangle$ for every $k$.
- By the iterative bounds, the lower bound $\mathcal H_{2k+2}\ge c_{2k+2}((-\mathcal L_0^{\mathfrak w})\mathcal S_{2k+2}^N-(\mathcal N+k)^{-1-\delta}(-\mathcal L_0))$ and the upper bound $\mathcal H_{2k+1}\le c_{2k+1}(\dots)$ can be inserted. The resulting forms are, for $\mathfrak n^N$ (second chaos, $k_{2:n}=0$, $k_1=0$, Laplace variable $\lambda N^2$), twice the sums of the replacement lemmas, to which the integral estimate applies. This gives, for each $k$, the source's (5.1) and (5.3): an upper bound $C(|\mathfrak w|)k^{3+\delta}$ times $(\log(1+\lambda^{-1}))^{\theta_{2k+3}}$ plus a term of lower order, and a lower bound $C(|\mathfrak w|)k^{-3-\delta}(\log(1+\lambda^{-1}))^{2/3}$ divided by a power of $\log(1+\lambda^{-1})$ whose exponent is $(\frac23-\theta_{2k+2})\bigl(1+k(\frac92+\frac32\delta)\bigr)$.
- The truncation depth is chosen as $k(\lambda)=(\log4)^{-1}\log\log\log(1+\lambda^{-1})$, rounded to an integer. With the closed form $\theta_k=\frac23(1-(-\frac12)^{k-2})$ this gives $\theta_{2k(\lambda)+3}-\frac23\le\frac1{3\log\log(1+\lambda^{-1})}$ and the reverse for $\theta_{2k(\lambda)+2}$, so that $(\log(1+\lambda^{-1}))^{\pm(\theta-2/3)}$ is bounded by $e^{1/3}$, while $k(\lambda)^{3+\delta}\le(\log\log\log(1+\lambda^{-1}))^{3+\delta}$; the lower-order terms are bounded by a constant, as they go to $0$ as $\lambda\to0$.

## Expansion

Break the proof down: state the evaluation of the resolvent form at $\mathfrak n^N$ as twice the diagonal sum for the upper and the lower bound separately, the resulting bound for each $k$, and the estimates of $\theta_{2k+3}$, $\theta_{2k+2}$ and the powers of $k$ at $k(\lambda)$.

## Sources

- G. De Gaspari and L. A. Haunschmid-Sibitz, [*$(\log t)^{2/3}$-superdiffusivity for the 2d stochastic Burgers equation*](https://doi.org/10.1214/24-EJP1249), Electron. J. Probab. 29 (2024), 1–34, read in [arXiv:2404.07728v2](https://arxiv.org/abs/2404.07728v2) (2 December 2024), whose numbering is used; the published numbering and text were not checked: §5, proof of Theorem 1.1, pp. 20–22.
- C. Landim, J. Quastel, M. Salmhofer and H. T. Yau, *Superdiffusivity of asymmetric exclusion process in dimensions one and two*, Comm. Math. Phys. 244 (2004), 455–481, Lemma 2.1 (as cited by the source).

# Strong-coupling $(\log t)^{2/3}$ superdiffusivity of the 2D stochastic Burgers equation

At fixed non-vanishing coupling $\lambda \neq 0$, the stationary 2D conservative stochastic Burgers equation exhibits the stronger $(\log t)^{2/3}$ superdiffusivity exponent: the infinite-volume limits of $\widehat{D}_N(\mu) = \int_0^\infty e^{-\mu t} t D_N(t)\,dt$ scale as $\mu^{-2}(\log \mu^{-1})^{2/3}$ up to $(\log\log|\log \mu|)^{\pm(3 + \delta)}$ factors.

Let $\mathfrak{w} \in \mathbb{R}^2 \setminus \{0\}$, let $\lambda \neq 0$, and for each torus side length $2\pi N$ ($N \ge 1$) let $\eta_N$ be the stationary regularized 2D conservative stochastic Burgers process on $\mathbb{T}^2_N$ with Green–Kubo bulk diffusivity $D_N(t)$ and Laplace transform $\widehat{D}_N(\mu) := \int_0^\infty e^{-\mu t}\, t\, D_N(t)\,dt$ ($\mu > 0$).

**Theorem (De Gaspari–Haunschmid-Sibitz $(\log t)^{2/3}$ superdiffusivity of 2D stochastic Burgers).** For every $\delta \in (0, 1)$, there exists a constant $C = C(|\mathfrak{w}|, \lambda, \delta) \in (0, \infty)$ such that for all sufficiently small $\mu > 0$,

$$
\frac{1}{C\, \mu^2}\, |\log \mu|^{2/3}\, \bigl(\log\log |\log \mu|\bigr)^{-(3 + \delta)} \le \liminf_{N \to \infty} \widehat{D}_N(\mu) \le \limsup_{N \to \infty} \widehat{D}_N(\mu) \le \frac{C}{\mu^2}\, |\log \mu|^{2/3}\, \bigl(\log\log |\log \mu|\bigr)^{3 + \delta}.
$$

This is Theorem 1.1 of De Gaspari and Haunschmid-Sibitz ([arXiv:2404.07728v2](https://arxiv.org/abs/2404.07728v2), p. 4; see Sources). The source's Laplace variable is the $\mu$ of this page, and its drift vector is the product $\lambda\mathfrak{w}$ of the coupling and the drift vector above (it has no separate coupling), so its constant $C(|\mathfrak w|)$, which may depend on $\delta$ as $\delta$ is fixed before it, depends on $|\lambda\mathfrak{w}|$ only and this page's $C(|\mathfrak{w}|, \lambda, \delta)$ restates it; see the [parameter page](parameters-and-comparison-operators-of-the-2d-burgers-iteration.md) for the relation of its conventions to the folder's.

## Remarks

The source's claims beyond the statement above. "Thus, the theorem says that $D(t)$ grows like $(\log t)^{2/3}$, at least in a weak Tauberian sense." (after Theorem 1.1, p. 4). "Our result can be seen as an analog of [Yau04] in the continuum and is also the first critical SPDE for which $(\log t)^{2/3}$ superdiffusivity has been proven, to the best of the authors' knowledge." (§1, p. 2). The refereed version of the source was not opened to check the wording.

## Depends on

- [Green–Kubo bulk diffusivity and Laplace-transform resolvent identity](bulk-diffusivity-and-green-kubo-resolvent-representation.md)

## Proof depends on

- [Laplace transform of the 2D stochastic Burgers bulk diffusivity as a resolvent form](laplace-transform-of-the-2d-burgers-bulk-diffusivity-as-a-resolvent-form.md)
- [Resolvent form of the 2D stochastic Burgers second-chaos vector at the optimal truncation depth](resolvent-form-at-the-optimal-truncation-depth-for-2d-burgers.md)
- Since $\log(1+\lambda^{-1})\sim|\log\lambda|$ as $\lambda\downarrow0$, the source's identity

    $$\mathcal D^N(\lambda)=\lambda^{-2}+\lambda^{-2}|\mathfrak w|^2\langle\mathfrak n^N,(\lambda N^2-\mathcal L^N)^{-1}\mathfrak n^N\rangle$$

    and the two-sided bound on the inner product give the bounds on $\mathcal D^N(\lambda)$ for every $N$, and taking $\limsup$ and $\liminf$ in $N$ gives the theorem (§5, pp. 21–22).

## Sources

- G. De Gaspari and L. A. Haunschmid-Sibitz, *$(\log t)^{2/3}$-superdiffusivity for the 2d stochastic Burgers equation*, [arXiv:2404.07728v2](https://arxiv.org/abs/2404.07728v2) (2 December 2024), the open copy read, whose numbering and page numbers are used here: Theorem 1.1, p. 4, and its proof in §§3–5 and Appendix A, pp. 7–31. It is published as Electron. J. Probab. 29 (2024), 1–34, [doi:10.1214/24-EJP1249](https://doi.org/10.1214/24-EJP1249); the published text was not opened, so its numbering and text were not checked.
- H.-T. Yau, *$(\log t)^{2/3}$ law of the two dimensional asymmetric simple exclusion process*, Ann. of Math. (2) 159 (2004), 377–405, Theorem 1.1, [Annals](https://doi.org/10.4007/annals.2004.159.377).
- L. A. Haunschmid-Sibitz, *Scaling Limits and Critical Phenomena in Interacting Particle Systems*, PhD thesis, TU Wien (2024), Chapter 3, Theorem 3.1.1 (the same theorem; a secondary source), [TU Wien](https://repositum.tuwien.at/handle/20.500.12708/201133).

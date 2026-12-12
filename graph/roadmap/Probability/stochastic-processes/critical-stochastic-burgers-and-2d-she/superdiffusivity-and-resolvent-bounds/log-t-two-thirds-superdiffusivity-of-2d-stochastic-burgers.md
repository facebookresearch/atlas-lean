# Strong-coupling $(\log t)^{2/3}$ superdiffusivity of the 2D stochastic Burgers equation

At fixed non-vanishing coupling $\lambda \neq 0$, the stationary 2D conservative stochastic Burgers equation exhibits the stronger $(\log t)^{2/3}$ superdiffusivity exponent: the infinite-volume limits of $\widehat{D}_N(\mu) = \int_0^\infty e^{-\mu t} t D_N(t)\,dt$ scale as $\mu^{-2}(\log \mu^{-1})^{2/3}$ up to $(\log\log|\log \mu|)^{\pm(3 + \delta)}$ factors.

Let $\mathfrak{w} \in \mathbb{R}^2 \setminus \{0\}$, let $\lambda \neq 0$, and for each torus side length $2\pi N$ ($N \ge 1$) let $\eta_N$ be the stationary regularized 2D conservative stochastic Burgers process on $\mathbb{T}^2_N$ with Green–Kubo bulk diffusivity $D_N(t)$ and Laplace transform $\widehat{D}_N(\mu) := \int_0^\infty e^{-\mu t}\, t\, D_N(t)\,dt$ ($\mu > 0$).

**Claimed theorem (De Gaspari–Haunschmid-Sibitz $(\log t)^{2/3}$ superdiffusivity of 2D stochastic Burgers).** It has been claimed in G. De Gaspari and L. A. Haunschmid-Sibitz, [*$(\log t)^{2/3}$-superdiffusivity for the 2d stochastic Burgers equation*](https://arxiv.org/abs/2404.07728v2), arXiv:2404.07728v2 (2 December 2024; a preprint) as Theorem 1.1 (version of 2 December 2024) that, for every $\delta \in (0, 1)$, there exists a constant $C = C(|\mathfrak{w}|, \lambda, \delta) \in (0, \infty)$ such that for all sufficiently small $\mu > 0$,

$$
\frac{1}{C\, \mu^2}\, |\log \mu|^{2/3}\, \bigl(\log\log |\log \mu|\bigr)^{-(3 + \delta)} \le \liminf_{N \to \infty} \widehat{D}_N(\mu) \le \limsup_{N \to \infty} \widehat{D}_N(\mu) \le \frac{C}{\mu^2}\, |\log \mu|^{2/3}\, \bigl(\log\log |\log \mu|\bigr)^{3 + \delta}.
$$

In the source's words, $D(t)$ grows like $(\log t)^{2/3}$ 'at least in a weak Tauberian sense' (after Theorem 1.1, p. 4); the source calls the result an analogue of Yau's $(\log t)^{2/3}$ law for 2D ASEP in the continuum. The source's Laplace variable is the $\mu$ of this page, and its drift vector is the product $\lambda\mathfrak{w}$ of the coupling and the drift vector above (it has no separate coupling), so its constant depends on $|\lambda\mathfrak{w}|$ only and this page's $C(|\mathfrak{w}|, \lambda, \delta)$ restates it. The source is a preprint; no published version is listed. The first author's 2024 thesis states the same theorem as its Theorem 3.1.1; a thesis is not a settling source.

## Depends on

- [Diagonal replacement lemma for the iterated operator $\mathcal{A}_- (\mu - \mathcal{L}_0 G(\mu - \mathcal{L}_0))^{-1} \mathcal{A}_+$](replacement-lemma-for-2d-burgers-and-akpz-operators.md)
- [Green–Kubo bulk diffusivity and Laplace-transform resolvent identity](bulk-diffusivity-and-green-kubo-resolvent-representation.md)

## Proof depends on

- [Diagonal replacement lemma for the iterated operator $\mathcal{A}_- (\mu - \mathcal{L}_0 G(\mu - \mathcal{L}_0))^{-1} \mathcal{A}_+$](replacement-lemma-for-2d-burgers-and-akpz-operators.md)
- [Green–Kubo bulk diffusivity and Laplace-transform resolvent identity](bulk-diffusivity-and-green-kubo-resolvent-representation.md)
- [Resolvent form of the 2D stochastic Burgers second-chaos vector at the optimal truncation depth, as a statement](resolvent-form-at-the-optimal-truncation-depth-for-2d-burgers.md)

## Expansion

The source's proof is distributed over the pages listed above: the resolvent form at the optimal truncation depth follows from the iterative bounds, whose proof uses the decomposition, the diagonal and off-diagonal bounds and the two replacement lemmas; each of these pages names the steps of its own proof that are not yet broken down. The last step, passing from the resolvent form to the bounds on the Laplace transform of the bulk diffusivity and taking $\liminf_N$ and $\limsup_N$, is the identity of the [Green–Kubo page](bulk-diffusivity-and-green-kubo-resolvent-representation.md), which holds for every $N$, so that the bounds, being uniform in $N$, pass to the limits; this is stated in the source's proof of Theorem 1.1, p. 22.

## Sources

- G. De Gaspari and L. A. Haunschmid-Sibitz, [*$(\log t)^{2/3}$-superdiffusivity for the 2d stochastic Burgers equation*](https://arxiv.org/abs/2404.07728v2), arXiv:2404.07728v2 (2 December 2024; a preprint), Theorem 1.1, p. 4, and §§3–5 and Appendix A (version of 2 December 2024).
- L. A. Haunschmid-Sibitz, *Scaling Limits and Critical Phenomena in Interacting Particle Systems*, PhD thesis, TU Wien (2024), Chapter 3 (joint with D. De Gaspari), pp. 85–118, Theorem 3.1.1 (the same theorem; not a settling source), [TU Wien](https://repositum.tuwien.at/handle/20.500.12708/201133).
- H.-T. Yau, *$(log t)^{2/3}$ law of the two dimensional asymmetric simple exclusion process*, Ann. of Math. (2) 159 (2004), 377–405, Theorem 1.1, [Annals](https://doi.org/10.4007/annals.2004.159.377).

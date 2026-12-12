# Weak-coupling Gaussian scaling limit of the conservative stochastic Burgers equation

Let $d\ge2$, let $\mathfrak w\in\mathbb R^d\setminus\{0\}$ and $T>0$. For $\varepsilon>0$ let $\eta^\varepsilon$ be the stationary solution of the regularized conservative stochastic Burgers equation on $\mathbb T^d$ with the logarithmic weak-coupling constant of the source, started from the spatial white noise $\mu$ it preserves. Then there is a constant $D_{\rm SHE}>0$, depending only on the dimension and on $|\mathfrak w|$, such that as $\varepsilon\to0$ the field $\eta^\varepsilon$ converges in law in $C([0,T],\mathcal S'(\mathbb T^d))$ to the unique stationary solution of

$$\partial_t\eta=\tfrac12\bigl(\Delta+D_{\rm SHE}(\mathfrak w\cdot\nabla)^2\bigr)\eta+\bigl(-\Delta-D_{\rm SHE}(\mathfrak w\cdot\nabla)^2\bigr)^{1/2}\xi,\qquad\eta(0,\cdot)=\mu,$$

where $(\mathfrak w\cdot\nabla)^2$ is the operator with Fourier multiplier $-(\mathfrak w\cdot k)^2$. In dimension two the constant is explicit,

$$D_{\rm SHE}=\frac1{|\mathfrak w|^2}\Bigl[\Bigl(\frac{3|\mathfrak w|^2}{2\pi}+1\Bigr)^{2/3}-1\Bigr].$$

## Depends on

- [Diagonal replacement lemma for the iterated operator $\mathcal{A}_- (\mu - \mathcal{L}_0 G(\mu - \mathcal{L}_0))^{-1} \mathcal{A}_+$](replacement-lemma-for-2d-burgers-and-akpz-operators.md)
- [Green–Kubo bulk diffusivity and Laplace-transform resolvent identity](bulk-diffusivity-and-green-kubo-resolvent-representation.md)

## Proof depends on

- The weak-coupling replacement of the iterated resolvent operators by diagonal ones, and the fixed-point relation it produces for the effective multiplier, of which this graph has only the replacement lemma above.
- The martingale problem for the generator, with approximate solutions of its resolvent equation and the Itô trick, and the tightness that identifies the limit.

## Expansion

Break the proof down as for the anisotropic KPZ limit: the weak-coupling replacement lemma, the fixed-point relation giving $D_{\rm SHE}$, the approximate resolvent solutions with the Itô trick, and the tightness and identification.

## Sources

- G. Cannizzaro, M. Gubinelli and F. Toninelli, *Gaussian fluctuations for the stochastic Burgers equation in dimension $d\ge2$*, *Communications in Mathematical Physics* 405 (2024), article 89, [DOI](https://doi.org/10.1007/s00220-024-04966-z); read in [arXiv:2304.05730v2](https://arxiv.org/abs/2304.05730) of 16 October 2023, Theorem 1.3 with (1.8) and (1.9). The published version's numbering and text were not checked.

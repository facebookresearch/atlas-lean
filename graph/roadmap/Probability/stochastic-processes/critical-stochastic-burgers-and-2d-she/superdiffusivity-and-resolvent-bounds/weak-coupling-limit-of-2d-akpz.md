# Weak-coupling Gaussian scaling limit of the 2D anisotropic KPZ equation

On the two-dimensional torus $\mathbb T^2$ of side $2\pi$, the anisotropic KPZ equation regularized at level $N>1$ is

$$\partial_th^N=\tfrac12\Delta h^N+\lambda_N\mathcal N_N[h^N]+\xi,\qquad h^N(0,\cdot)=\chi,$$

with $\xi$ a [space-time white noise](../../stochastic-heat-equation-and-kpz/space-time-white-noise-and-walsh-integral.md), $\Pi_N$ the Fourier cutoff $\widehat{\Pi_Nw}(k)=\widehat w(k)\mathbf 1_{|k|\le N}$, the nonlinearity $\mathcal N_N[h]=\Pi_N\bigl((\Pi_N\partial_1h)^2-(\Pi_N\partial_2h)^2\bigr)$, and the weak coupling $\lambda_N=\hat\lambda(\log N)^{-1/2}$ for a fixed $\hat\lambda>0$. The equation and its cutoffs agree with those of [the critical equations page](critical-2d-stochastic-burgers-and-anisotropic-kpz-equations.md) up to the diffusive rescaling that turns the cutoff scale into the torus size, on the nonzero Fourier modes; the linked equation is written for those modes only. A solution is **almost stationary** when it starts from $\chi$ with $(-\Delta)^{1/2}\chi$ a spatial white noise on $\mathbb T^2$ with the constant mode removed, that is, from a Gaussian free field; here its constant mode is fixed to be $0$. The equation preserves this law except for the zero mode. Assume from now on that $h^N$ is almost stationary and that $\chi$ is independent of the noise $\xi$. Set

$$c(\hat\lambda)=\frac{\hat\lambda^2}{\pi},\qquad\nu_{\rm eff}=\sqrt{2c(\hat\lambda)+1}=\sqrt{1+\frac{2\hat\lambda^2}{\pi}}.$$

For this start two statements hold. First, the bulk diffusion coefficient

$$D^N_{\rm bulk}(t)=1+\frac{2\lambda_N^2}t\int_0^t\!\!\int_0^s\!\!\int_{\mathbb T^2}\mathbb E\bigl[\mathcal N_N[h^N](r,x)\,\mathcal N_N[h^N](0,0)\bigr]\,dx\,dr\,ds$$

converges for every $t>0$: $\lim_{N\to\infty}D^N_{\rm bulk}(t)=\nu_{\rm eff}$, which is strictly greater than the value $1$ of the linear equation. Second, for every $T>0$ the field $h^N$ converges in distribution in $C([0,T],\mathcal D'(\mathbb T^2))$ to the solution of

$$\partial_th=\frac{\nu_{\rm eff}}2\Delta h+\sqrt{\nu_{\rm eff}}\,\xi,\qquad h(0,\cdot)=\chi.$$

## Depends on

- [Critical 2D stochastic Burgers and anisotropic KPZ equations](critical-2d-stochastic-burgers-and-anisotropic-kpz-equations.md), whose normalization on the large torus corresponds to the one above on the nonzero Fourier modes, after the diffusive rescaling that turns the cutoff scale into the torus size.
- [Space-time white noise and the Walsh integral](../../stochastic-heat-equation-and-kpz/space-time-white-noise-and-walsh-integral.md)

## Proof depends on

- [Diagonal replacement lemma for the iterated operator $\mathcal{A}_- (\mu - \mathcal{L}_0 G(\mu - \mathcal{L}_0))^{-1} \mathcal{A}_+$](replacement-lemma-for-2d-burgers-and-akpz-operators.md)
- [Green–Kubo bulk diffusivity and Laplace-transform resolvent identity](bulk-diffusivity-and-green-kubo-resolvent-representation.md)
- The refinement of the iterative scheme of Yau and of the authors' earlier work, by which the nested resolvent operators are replaced by diagonal ones with a vanishing error, and the fixed-point relation this produces for the effective multiplier; the martingale problem for the generator, with approximate solutions of its resolvent equation and the Itô trick; and the tightness that identifies the limit. This graph has no pages for those steps beyond the replacement lemma.

## Expansion

Break the proof down: the weak-coupling form of the replacement lemma, in which the off-diagonal errors vanish rather than staying bounded; the fixed-point relation in the logarithmic scale variable that produces $\nu_{\rm eff}$; the approximate resolvent solutions and the Itô trick behind the martingale problem; and the tightness and identification of the limit.

## Sources

- G. Cannizzaro, D. Erhard and F. Toninelli, *Weak coupling limit of the Anisotropic KPZ equation*, *Duke Mathematical Journal* 172 (2023), no. 16, 3013–3104, [DOI](https://doi.org/10.1215/00127094-2022-0094); read in [arXiv:2108.09046v1](https://arxiv.org/abs/2108.09046) of 20 August 2021: (1.5), (1.7), (1.8), (1.9), Definition 1.1 with (1.10) and Remark 1.2, (1.11), Theorem 1.3 with (1.12) and (1.13), and Theorem 1.4 with (1.14). The published version's numbering and text were not checked; the node's source line cites its Theorems 1.1 and 1.2.

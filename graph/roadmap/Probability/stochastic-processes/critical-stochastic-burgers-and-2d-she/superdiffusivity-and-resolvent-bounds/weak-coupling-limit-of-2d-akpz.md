# Weak-coupling Gaussian scaling limit of the 2D anisotropic KPZ equation

On the two-dimensional torus, let $h^N$ be the almost stationary solution of the regularized anisotropic KPZ equation at ultraviolet cutoff $N$, with coupling constant tuned logarithmically, $\lambda_N=\hat\lambda(\log N)^{-1/2}$ for a fixed $\hat\lambda>0$, started from the spatial white noise it preserves. Set

$$c(\hat\lambda)=\frac{\hat\lambda^2}{\pi},\qquad \nu_{\rm eff}=\sqrt{2c(\hat\lambda)+1}=\sqrt{1+\frac{2\hat\lambda^2}{\pi}}.$$

Two statements hold. First, the bulk diffusion coefficient $D^N_{\rm bulk}(t)$ of $h^N$, defined through the Green–Kubo expression of [the diffusivity page](bulk-diffusivity-and-green-kubo-resolvent-representation.md), converges for every $t\ge0$: $\lim_{N\to\infty}D^N_{\rm bulk}(t)=\nu_{\rm eff}$, which is strictly greater than the value $1$ that the linear equation gives. Second, for every $T>0$ the field $h^N$ converges in distribution in $C([0,T],\mathcal D'(\mathbb T^2))$ to the stationary solution of the renormalized linear equation

$$\partial_th=\frac{\nu_{\rm eff}}2\Delta h+\sqrt{\nu_{\rm eff}}\,\xi,$$

started from the white noise.

## Depends on

- [Diagonal replacement lemma for the iterated operator $\mathcal{A}_- (\mu - \mathcal{L}_0 G(\mu - \mathcal{L}_0))^{-1} \mathcal{A}_+$](replacement-lemma-for-2d-burgers-and-akpz-operators.md)
- [Green–Kubo bulk diffusivity and Laplace-transform resolvent identity](bulk-diffusivity-and-green-kubo-resolvent-representation.md)

## Proof depends on

- The refinement of the iterative scheme of Yau and of the authors' earlier work, by which the nested resolvent operators are replaced by diagonal ones with a controlled error, and the fixed-point relation this produces for the effective multiplier; this graph has no pages for those steps beyond the replacement lemma above.
- The martingale problem for the generator, with approximate solutions of its resolvent equation and the Itô trick, and the tightness that identifies the limit.

## Expansion

Break the proof down: the weak-coupling form of the replacement lemma, in which the off-diagonal errors vanish rather than staying bounded; the fixed-point relation in the logarithmic scale variable that produces $\nu_{\rm eff}$; the approximate resolvent solutions and the Itô trick behind the martingale problem; and the tightness and identification of the limit.

## Sources

- G. Cannizzaro, D. Erhard and F. Toninelli, *Weak coupling limit of the Anisotropic KPZ equation*, *Duke Mathematical Journal* 172 (2023), 3013–3104, [DOI](https://doi.org/10.1215/00127094-2022-0094); read in [arXiv:2108.09046v1](https://arxiv.org/abs/2108.09046) of 20 August 2021, Theorem 1.3 with (1.12) and (1.13) and Theorem 1.4 with (1.14). The published version's numbering and text were not checked; the node's source line cites its Theorems 1.1 and 1.2.

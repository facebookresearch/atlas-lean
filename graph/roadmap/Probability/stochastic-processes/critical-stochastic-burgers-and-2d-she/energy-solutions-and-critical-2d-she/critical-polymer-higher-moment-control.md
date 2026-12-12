# Higher-moment control for critical 2D polymer partition functions

Let $1<p,q<\infty$ satisfy $p^{-1}+q^{-1}=1$, let $h\ge3$ be an integer, and let $w:\mathbb{R}^2\to(0,\infty)$ have Lipschitz-continuous logarithm. For $N\le\widetilde N$, let $\beta_{\widetilde N}$ lie in the $\vartheta$-critical window and let $\mathcal{Z}^{(N,\widetilde N)}(\varphi,\psi)$ be the length-$N$ averaged partition function with disorder strength $\beta_{\widetilde N}$.

For a function $f$ on $\mathbb{R}^2$ write $f_N(z):=f(z/\sqrt{N})$ for $z\in\mathbb{Z}^2$. If $B$ is a ball supporting $\psi$, put $B_N:=\{z\in\mathbb{Z}^2:z/\sqrt N\in B\}$. There are constants $C,C'<\infty$ such that, uniformly for all sufficiently large $N\le\widetilde N$ and locally integrable $\varphi,\psi$,

$$
\left|\mathbb{E}\!\left[
\bigl(\mathcal{Z}^{(N,\widetilde N)}(\varphi,\psi)
-\mathbb{E}\mathcal{Z}^{(N,\widetilde N)}(\varphi,\psi)\bigr)^h
\right]\right|
\le \frac{C}{\log(1+\widetilde N/N)}\,
\frac{\|\varphi_N/w_N\|_{\ell^p}^h}{N^h}
\|\psi_N\|_{\ell^\infty}^h
\|w_N\mathbf{1}_{B_N}\|_{\ell^q}^h
$$

and hence

$$
\left|\mathbb{E}\!\left[
\bigl(\mathcal{Z}^{(N,\widetilde N)}(\varphi,\psi)
-\mathbb{E}\mathcal{Z}^{(N,\widetilde N)}(\varphi,\psi)\bigr)^h
\right]\right|
\le \frac{C'}{\log(1+\widetilde N/N)}
\|\varphi/w\|_{L^p}^h\|\psi\|_\infty^h\|w\mathbf{1}_B\|_{L^q}^h.
$$

The same bound applies to the block variables and multilinear coarse-grained model used in the critical-window construction.

## Depends on

- [Critical-window rescaled partition flow for the 2D directed polymer](critical-window-rescaled-polymer-partition-flow.md)

## Proof depends on

- [Critical-window rescaled partition flow for the 2D directed polymer](critical-window-rescaled-polymer-partition-flow.md)

## Sources

- F. Caravenna, R. Sun, and N. Zygouras, *The critical 2d Stochastic Heat Flow*, *Inventiones Mathematicae* 233 (2023), 325–460, Theorem 6.1, equation (6.2), Lemma 7.2, and Theorem 8.1. Read in the authors' submitted-final manuscript dated 2023-01-31, whose numbering these locators follow; the published *Inventiones Mathematicae* numbering and text were not checked.

# Higher-moment control for critical 2D polymer partition functions

Let $1<p,q<\infty$ satisfy $p^{-1}+q^{-1}=1$, let $h\ge3$ be an integer, and let $w:\mathbb{R}^2\to(0,\infty)$ have Lipschitz-continuous logarithm. For $N\le\widetilde N$, let $\beta_{\widetilde N}$ lie in the $\vartheta$-critical window.

For $v\in\mathbb{Z}^2$, let the source's cell $B(v)$ be

$$
B(v):=\{x\in\mathbb{R}^2:|x_1-v_1|+|x_2-v_2|<1\},
$$

which has area $2$. For every locally integrable $f:\mathbb{R}^2\to\mathbb{R}$, equation (3.9) defines the cell average

$$
f_N(v):=\frac{1}{|B(v)|}\int_{B(v)}f(x/\sqrt N)\,dx
=\frac12\int_{B(v)}f(x/\sqrt N)\,dx.
$$

In particular this definition applies to $\varphi_N$, $\psi_N$, and $w_N$; these are not point evaluations. Define the length-$N$ averaged partition function at disorder strength $\beta_{\widetilde N}$ by equations (3.8) and (3.10):

$$
\begin{aligned}
\mathcal{Z}^{(N,\widetilde N)}(\varphi,\psi)
&:=Z^{\beta_{\widetilde N}}_{N,1}(\varphi,\psi)\\
&:=\frac1N\sum_{v,w\in\mathbb{Z}^2_{\mathrm{even}}}
\varphi_N(v)
Z^{\beta_{\widetilde N},\omega}_{0,N}(v,w)
\psi_N(w).
\end{aligned}
$$

If $B$ is a ball supporting $\psi$, put $B_N:=\{z\in\mathbb{Z}^2:z/\sqrt N\in B\}$. There are constants $C,C'<\infty$ such that, uniformly for all sufficiently large $N\le\widetilde N$ and locally integrable $\varphi,\psi$,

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

## Depends on

- [Critical-window rescaled partition flow for the 2D directed polymer](critical-window-rescaled-polymer-partition-flow.md)

## Proof depends on

- [Critical-window rescaled partition flow for the 2D directed polymer](critical-window-rescaled-polymer-partition-flow.md)

## Expansion

Expand the source's Section 6 proof: the $h$-fold polynomial-chaos expansion and its interacting-walk partitions, the resummation into $U$- and $V$-blocks, Proposition 6.6's operator bounds, the multiple-walk Green-function estimates in Lemmas 6.7–6.8, and the weighted-convolution proof of Proposition 6.6.

## Sources

- F. Caravenna, R. Sun, and N. Zygouras, *The critical 2d Stochastic Heat Flow*, *Inventiones Mathematicae* 233 (2023), 325–460, equations (3.8)–(3.10), Theorem 6.1, equation (6.2), Lemma 7.2, and Theorem 8.1. Read in the authors' submitted-final manuscript dated 2023-01-31, whose numbering these locators follow; the published *Inventiones Mathematicae* numbering and text were not checked.

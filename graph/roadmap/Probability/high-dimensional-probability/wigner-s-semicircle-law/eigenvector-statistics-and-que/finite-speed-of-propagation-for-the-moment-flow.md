# Finite speed of propagation for the eigenvector moment flow

The short-range dynamics is the cutoff of the moment flow generator at range $\ell$: with $c_{jk}(s)$ the coefficients of the generator $\mathcal B$ of [the eigenvector moment flow](dyson-eigenvector-flow-and-moment-flow.md),

$$(\mathcal Sf)(\boldsymbol\eta)=\sum_{0<|j-k|\le\ell}c_{jk}(s)\,2\eta_j(1+2\eta_k)\bigl(f(\boldsymbol\eta^{jk})-f(\boldsymbol\eta)\bigr),$$

$\mathcal L=\mathcal B-\mathcal S$ being the long-range part, and $U_{\mathcal S}(s,t)$ the semigroup it generates. Write $r_t(\boldsymbol\eta,\boldsymbol\xi)=(U_{\mathcal S}(0,t)\delta_{\boldsymbol\eta})(\boldsymbol\xi)$ for its kernel. Listing the particles of $\boldsymbol\eta$ and $\boldsymbol\xi$ in nondecreasing order as $x_1\le\dots\le x_n$ and $y_1\le\dots\le y_n$, the distance is $d(\boldsymbol\eta,\boldsymbol\xi)=\sum_{\alpha}|x_\alpha-y_\alpha|$, which equals the minimum of $\sum_\alpha|x_\alpha-y_{\sigma(\alpha)}|$ over permutations. The rigidity condition with exponent $\omega$ is that $|\lambda_k(t)-\gamma_k|<N^{-2/3+\omega}\hat k^{-1/3}$ for all $t\in[0,1]$ and all $k$, where $\gamma_k$ is the $k$th classical semicircle quantile and $\hat k=\min(k,N+1-k)$. Configurations of $n$ particles on $[\![1,N]\!]$ form $\Omega_n$.

Fix $\alpha,\varepsilon>0$, assume the eigenvalue path satisfies the rigidity condition with an exponent $\omega$ such that $N^\omega\ll\ell$, and take $\ell\ge Nt$ for the short-range cutoff. Then, for every $D>0$,

- uniformly in $\boldsymbol\eta$ supported in $[\![\alpha N,(1-\alpha)N]\!]$ and in $t>0$, $d(\boldsymbol\eta,\boldsymbol\xi)\ge N^\varepsilon\ell$ implies $\mathbb P\bigl(r_t(\boldsymbol\eta,\boldsymbol\xi)>e^{-N^{\varepsilon/2}}\bigr)=O(N^{-D})$;
- uniformly in $\boldsymbol\eta$ supported in $[\![1,N]\!]$ and in $t>0$, the same holds once $d(\boldsymbol\eta,\boldsymbol\xi)\ge N^{1/3+\varepsilon}\ell^{2/3}$.

The probability is integration with respect to the matrix Dyson Brownian motion. This is the symmetric case $\beta=1$; the source notes that the Hermitian case $\beta=2$ follows with notational changes.

## Depends on

- [Dyson eigenvector flow and the Bourgade–Yau eigenvector moment flow](dyson-eigenvector-flow-and-moment-flow.md)
- [Classical semicircle eigenvalue quantiles](../local-laws-and-rigidity/classical-semicircle-eigenvalue-quantiles.md), for the quantiles $\gamma_k$

## Proof depends on

- The source's construction of weight functions adapted to the eigenvalue path, and its estimates on the short-range generator.

## Remarks

The source's claims beyond the statement above. It states the rigidity hypothesis as a condition the eigenvalue path satisfies, namely its event (4.5), while taking the probability in the conclusion with respect to the Dyson Brownian motion, and it writes the cutoff conditions as $N^\omega\ll\ell$ and $\ell\ge Nt$ with the conclusion holding "uniformly in $\boldsymbol\eta$ … and $t>0$". This page keeps that wording.

## Expansion

Break the proof down: state the short-range dynamics and its cutoff, the weight functions the source builds along the path, and the energy estimate that turns them into the two distance thresholds.

## Sources

- P. Bourgade and H.-T. Yau, *The eigenvector moment flow and local quantum unique ergodicity*, read in [arXiv:1312.1301v6](https://arxiv.org/abs/1312.1301) of 10 January 2016, §6, (6.2) and (6.3), and Lemma 6.2 with (6.4). Published as *Communications in Mathematical Physics* 350 (2017), no. 1, 231–278, [DOI](https://doi.org/10.1007/s00220-016-2627-6).

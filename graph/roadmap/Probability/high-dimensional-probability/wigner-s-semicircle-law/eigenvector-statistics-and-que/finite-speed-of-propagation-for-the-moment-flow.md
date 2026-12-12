# Finite speed of propagation for the eigenvector moment flow

The short-range dynamics is the cutoff of the moment flow generator at range $\ell$: with $c_{jk}(s)$ the coefficients of the flow's generator $\mathcal B$,

$$(\mathcal Sf)(\boldsymbol\eta)=\sum_{|j-k|\le\ell}c_{jk}(s)\,2\eta_j(1+2\eta_k)\bigl(f(\boldsymbol\eta^{j,k})-f(\boldsymbol\eta)\bigr),$$

$\mathcal L=\mathcal B-\mathcal S$ being the long-range part, and $U_{\mathcal S}(s,t)$ the semigroup it generates. Write $r_t(\boldsymbol\eta,\boldsymbol\xi)=(U_{\mathcal S}(0,t)\delta_{\boldsymbol\eta})(\boldsymbol\xi)$ for its kernel. Listing the particles of $\boldsymbol\eta$ and $\boldsymbol\xi$ in nondecreasing order as $x_1\le\dots\le x_n$ and $y_1\le\dots\le y_n$, the distance is $d(\boldsymbol\eta,\boldsymbol\xi)=\sum_{\alpha}|x_\alpha-y_\alpha|$, which equals the minimum of $\sum_\alpha|x_\alpha-y_{\sigma(\alpha)}|$ over permutations. Spectral quantities are read on the spectral domain $\mathbf S(\omega,N)=\{z=E+i\eta:|E|\le\omega^{-1},\ N^{-1+\omega}\le\eta\le\omega^{-1}\}$. The rigidity condition with exponent $\omega$ is that $|\lambda_k(t)-\gamma_k|<N^{-2/3+\omega}\hat k^{-1/3}$ for all $t\in[0,1]$ and all $k$, where $\gamma_k$ is the $k$th classical semicircle quantile and $\hat k=\min(k,N+1-k)$. Configurations of $n$ particles on $[\![1,N]\!]$ form $\Omega_n$, and $f_t$ is the eigenvector moment flow on $\Omega_n$ of [the moment flow page](dyson-eigenvector-flow-and-moment-flow.md).

Fix $\alpha,\varepsilon>0$, assume the rigidity condition holds with an exponent $\omega$ satisfying $N^\omega\ll\ell$, and take $\ell\ge Nt$. Then, for every $D>0$,

- uniformly in $\boldsymbol\eta$ supported in $[\![\alpha N,(1-\alpha)N]\!]$ and in $t>0$, $d(\boldsymbol\eta,\boldsymbol\xi)\ge N^\varepsilon\ell$ implies $\mathbb P\bigl(r_t(\boldsymbol\eta,\boldsymbol\xi)>e^{-N^{\varepsilon/2}}\bigr)=O(N^{-D})$;
- uniformly in $\boldsymbol\eta$ supported in $[\![1,N]\!]$ and in $t>0$, the same holds once $d(\boldsymbol\eta,\boldsymbol\xi)\ge N^{1/3+\varepsilon}\ell^{2/3}$.

The probability is over the matrix Dyson Brownian motion. The source works in the symmetric case $\beta=1$, noting that the Hermitian case $\beta=2$ follows with notational changes.

## Depends on

- [Dyson eigenvector flow and the Bourgade–Yau eigenvector moment flow](dyson-eigenvector-flow-and-moment-flow.md)
- [Duality and reversibility of the eigenvector moment flow](eigenvector-moment-flow-duality-and-reversibility.md)
- [Generalized Wigner matrices and stochastic domination](../local-laws-and-rigidity/generalized-wigner-matrix-and-stochastic-domination.md)
- [Isotropic local semicircle law](../local-laws-and-rigidity/isotropic-local-semicircle-law.md), for $G$ and $m$
- [Classical semicircle eigenvalue quantiles](../local-laws-and-rigidity/classical-semicircle-eigenvalue-quantiles.md), for the quantiles $\gamma_k$

## Proof depends on

- The source's construction of weight functions adapted to the eigenvalue path and its estimates on the short-range generator, which this graph has no pages for.

## Expansion

Break the proof down: state the short-range dynamics and its cutoff, the weight functions the source builds along the path, and the energy estimate that turns them into the two distance thresholds.

## Sources

- P. Bourgade and H.-T. Yau, *The eigenvector moment flow and local quantum unique ergodicity*, *Communications in Mathematical Physics* 350 (2017), no. 1, 231–278 (received 10 January 2016, accepted 19 January 2016), [DOI](https://doi.org/10.1007/s00220-016-2627-6); read in [arXiv:1312.1301v6](https://arxiv.org/abs/1312.1301) of 10 January 2016, §6, (6.2) and (6.3), and Lemma 6.2 with (6.4). The published version's numbering and text were not checked.

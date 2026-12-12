# Flattened short-range dynamics estimate

Let $M_N$ be an initial matrix, which may be deterministic, let $(\boldsymbol\lambda,\mathbf u)$ evolve from it by the Dyson flows, and let $G(z)=(\mathbf u^*\boldsymbol\lambda\mathbf u-z)^{-1}$ be the Green function, with $m$ the Stieltjes transform of the semicircle law and $\eta=\Im z$. For $\omega>\xi>0$ and a unit vector $\mathbf q\in\mathbb R^N$, write $A_1(\mathbf q,\omega,\xi,N)$ for the event that

$$|\langle\mathbf q,G(z)\mathbf q\rangle-m(z)|<N^{\xi}\Bigl(\sqrt{\tfrac{\Im m(z)}{N\eta}}+\tfrac1{N\eta}\Bigr),\qquad\Bigl|\tfrac1N\operatorname{Tr}G(z)-m(z)\Bigr|<\tfrac{N^{\xi}}{N\eta}$$

for all $t\in[0,1]$ and all $z$ in the spectral domain $\mathbf S(\omega,N)=\{z=E+i\eta:|E|\le\omega^{-1},\ N^{-1+\omega}\le\eta\le\omega^{-1}\}$, and $A(\mathbf q,\omega,\xi,\nu,N)$ for the set of pairs $(H_0,\boldsymbol\lambda)$ for which $A_1$ has conditional probability at least $1-N^{-\nu}$. The short-range dynamics is the cutoff of the moment flow generator at range $\ell$: with $c_{jk}(s)$ the coefficients of the flow's generator $\mathcal B$,

$$(\mathcal Sf)(\boldsymbol\eta)=\sum_{|j-k|\le\ell}c_{jk}(s)\,2\eta_j(1+2\eta_k)\bigl(f(\boldsymbol\eta^{j,k})-f(\boldsymbol\eta)\bigr),$$

$\mathcal L=\mathcal B-\mathcal S$ being the long-range part, and $U_{\mathcal S}(s,t)$ the semigroup it generates. Write $r_t(\boldsymbol\eta,\boldsymbol\xi)=(U_{\mathcal S}(0,t)\delta_{\boldsymbol\eta})(\boldsymbol\xi)$ for its kernel. Listing the particles of $\boldsymbol\eta$ and $\boldsymbol\xi$ in nondecreasing order as $x_1\le\dots\le x_n$ and $y_1\le\dots\le y_n$, the distance is $d(\boldsymbol\eta,\boldsymbol\xi)=\sum_{\alpha}|x_\alpha-y_\alpha|$, which equals the minimum of $\sum_\alpha|x_\alpha-y_{\sigma(\alpha)}|$ over permutations.

For $a\in[\![1,N/2]\!]$ the flattening operator sets $(\mathrm{Flat}_a f)(\boldsymbol\eta)=f(\boldsymbol\eta)$ when $\boldsymbol\eta\subset[\![a,N+1-a]\!]$ and $1$ otherwise, and $\mathrm{Av}$ averages $\mathrm{Flat}_a$ over $a\in[\![\alpha N,2\alpha N]\!]$. The flattened observable is $g_t=U_{\mathcal S}(0,t)\,\mathrm{Av}f_0$, that is, $\partial_tg=\mathcal S(t)g$ with $g_0=\mathrm{Av}f_0$. Averaging writes $\mathrm{Av}(f)(\boldsymbol\eta)=a_{\boldsymbol\eta}f(\boldsymbol\eta)+(1-a_{\boldsymbol\eta})$ with $a_{\boldsymbol\eta}\in[0,1]$, where $a_{\boldsymbol\eta}=0$ unless $\boldsymbol\eta\subset[\![\alpha N,(1-\alpha)N]\!]$ and $a_{\boldsymbol\eta}=1$ when $\boldsymbol\eta\subset[\![2\alpha N,(1-2\alpha)N]\!]$. Hypothesis (7.17) of the source is the finite-speed input: for small $c,\alpha>0$, uniformly in configurations $\boldsymbol\eta\subset[\![\alpha N,(1-\alpha)N]\!]$ and in $s$, $d(\boldsymbol\eta,\boldsymbol\xi)>N^c\ell$ implies $r_s(\boldsymbol\eta,\boldsymbol\xi)<e^{-N^{c/2}}$ for large $N$.

Let $\varepsilon>0$ be small, $t=N^{-1+\varepsilon}$ and $\ell=N^\delta Nt$ for some $\delta>0$. There are small positive $\omega_0,\xi_0$ such that, whenever $0<\omega<\omega_0$, $0<\xi<\xi_0$, the matrix path lies in $A_1(\mathbf q,\omega,\xi,N)$ and (7.17) holds, every $z$ with $-3<\Re z<3$ and $N^{-1+2\omega}<\zeta<\min(N^{-1+\delta/2},N^{-3/4})$, where $\zeta=\Im z$, satisfies the one-particle bound, $g_t(k)$ being the value of $g_t$ at the configuration with its single particle at $k$,

$$\Bigl|\Im\sum_{k=1}^{N}\frac1N\frac{g_t(k)}{z-\lambda_k}-\Im m(z)\Bigr|\le CN^{\xi+\omega}\Bigl(\sqrt{\frac{\Im m(z)}{N\zeta}}+\frac1{N\zeta}\Bigr)+C\frac{\ell N^{2\omega}}{N}.$$

For $n$ particles the source gives the companion one-sided bound: with $k_0\in[\![1,N]\!]$, $z=\lambda_{k_0}+i\zeta$ and any configuration $\boldsymbol\eta$ carrying a particle at $k_0$,

$$\Im\sum_{k=1}^{N}\frac1N\frac{g_t(\boldsymbol\eta^{k_0k})}{z-\lambda_k}-\Im m(z)\bigl(a_{\boldsymbol\eta}f_t(\boldsymbol\eta\setminus k_0)+(1-a_{\boldsymbol\eta})\bigr)\le CN^{\xi+n\omega}\Bigl(\sqrt{\frac{\Im m(z)}{N\zeta}}+\frac1{N\zeta}\Bigr)+C\frac{\ell N^{2\omega}}{N},$$

where $\boldsymbol\eta\setminus k_0$ is $\boldsymbol\eta$ with one particle removed from $k_0$.

## Depends on

- [Dyson eigenvector flow and the Bourgade–Yau eigenvector moment flow](dyson-eigenvector-flow-and-moment-flow.md)
- [Duality and reversibility of the eigenvector moment flow](eigenvector-moment-flow-duality-and-reversibility.md)
- [Generalized Wigner matrices and stochastic domination](../local-laws-and-rigidity/generalized-wigner-matrix-and-stochastic-domination.md)
- [Isotropic local semicircle law](../local-laws-and-rigidity/isotropic-local-semicircle-law.md), for $G$ and $m$
- [Classical semicircle eigenvalue quantiles](../local-laws-and-rigidity/classical-semicircle-eigenvalue-quantiles.md), for the quantiles $\gamma_k$

## Proof depends on

- The source's comparison of $g_t$ with the averaged global dynamics and the isotropic local law on $A_1$, for which this graph has no pages.

## Expansion

Break the proof down: compare the flattened short-range observable with the averaged global one, state the isotropic local law input, and assemble the one- and $n$-particle bounds.

## Sources

- P. Bourgade and H.-T. Yau, *The eigenvector moment flow and local quantum unique ergodicity*, *Communications in Mathematical Physics* 350 (2017), no. 1, 231–278 (received 10 January 2016, accepted 19 January 2016), [DOI](https://doi.org/10.1007/s00220-016-2627-6); read in [arXiv:1312.1301v6](https://arxiv.org/abs/1312.1301) of 10 January 2016, §7.2 for the flattening and averaging operators, and §7, Lemma 7.3 with (7.8) and (7.9). The published version's numbering and text were not checked.

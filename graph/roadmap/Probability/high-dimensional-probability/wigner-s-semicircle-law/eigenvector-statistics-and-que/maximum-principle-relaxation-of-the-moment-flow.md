# Maximum principle relaxation of the eigenvector moment flow

Let $H_0$ be a symmetric generalized Wigner matrix with eigenvalues $\boldsymbol\lambda_0$ and eigenbasis $\mathbf u_0$, let $(\boldsymbol\lambda,\mathbf u)$ evolve by the Dyson flows from them, and let $G(z)=(\mathbf u^*\boldsymbol\lambda\mathbf u-z)^{-1}$ be the Green function, with $m$ the Stieltjes transform of the semicircle law and $\zeta=\Im z$. For $\omega>\xi>0$ and a unit vector $\mathbf q\in\mathbb R^N$, write $A_1(\mathbf q,\omega,\xi,N)$ for the event that

$$|\langle\mathbf q,G(z)\mathbf q\rangle-m(z)|<N^{\xi}\Bigl(\sqrt{\tfrac{\Im m(z)}{N\zeta}}+\tfrac1{N\zeta}\Bigr),\qquad\Bigl|\tfrac1N\operatorname{Tr}G(z)-m(z)\Bigr|<\tfrac{N^{\xi}}{N\zeta}$$

for all $t\in[0,1]$ and all $z$ in the spectral domain $\mathbf S(\omega,N)=\{z=E+i\zeta:|E|\le\omega^{-1},\ N^{-1+\omega}\le\zeta\le\omega^{-1}\}$, and $A(\mathbf q,\omega,\xi,\nu,N)$ for the set of pairs $(H_0,\boldsymbol\lambda)$ for which $A_1$ has conditional probability greater than $1-N^{-\nu}$. Configurations of $n$ particles on $[\![1,N]\!]$ form $\Omega_n$, and $f_t$ is the eigenvector moment flow on $\Omega_n$ of [the moment flow page](dyson-eigenvector-flow-and-moment-flow.md). This is the symmetric case $\beta=1$; the source notes that the Hermitian case $\beta=2$ follows with notational changes.

Let $n\in\mathbb N$ and let $f$ solve the eigenvector moment flow with initial matrix $H_0$ and path $\boldsymbol\lambda$ in $A(\mathbf q,\omega,\xi,\nu,N)$ for some $\nu>2$. Let $t=N^{-1/4+\delta}$ with $\delta\in(n\omega/2,1/4]$, and assume $\omega>\xi$ and $n\omega<1/2$. Then for every $\varepsilon>0$ and all large enough $N$,

$$\sup_{\boldsymbol\eta\in\Omega_n}|f_t(\boldsymbol\eta)-1|\le CN^{n\omega+\varepsilon-2\delta},$$

with $C$ depending on $\varepsilon,\omega,\delta,n$ and not on $\mathbf q$.

## Depends on

- [Dyson eigenvector flow and the Bourgade–Yau eigenvector moment flow](dyson-eigenvector-flow-and-moment-flow.md)
- [Generalized Wigner matrices and stochastic domination](../local-laws-and-rigidity/generalized-wigner-matrix-and-stochastic-domination.md)
- [Stieltjes transform and inversion](../spectral-laws-and-dyson-bm/stieltjes-transform-and-inversion.md), for $m$ and the resolvent
- [Wigner's semicircle law](../semicircle-law.md), the law whose Stieltjes transform $m$ is

## Proof depends on

- [Duality and reversibility of the eigenvector moment flow](eigenvector-moment-flow-duality-and-reversibility.md), for the averaging step.
- [Isotropic local semicircle law](../local-laws-and-rigidity/isotropic-local-semicircle-law.md), for $G$ and $m$, which the averaging step uses.
- The local spectral averaging step, which expresses averages of $f_t$ over eigenvalues in a window of width $\gg N^{-1}$ through $\langle\mathbf q,\Im G(z)\mathbf q\rangle$ and the isotropic local law, and the parabolic maximum principle applied where $f_t-1$ is extremal, with the generator's jumps split into short- and long-range parts.

## Expansion

Break the proof down: state the averaging estimate for $f_t$ over a spectral window, then the short- and long-range splitting of the generator, then the differential inequality the maximum satisfies and the integration that yields the exponent $n\omega+\varepsilon-2\delta$.

## Sources

- P. Bourgade and H.-T. Yau, *The eigenvector moment flow and local quantum unique ergodicity*, read in [arXiv:1312.1301v6](https://arxiv.org/abs/1312.1301) of 10 January 2016, §4, Theorem 4.3 with (4.9), the good sets (4.4) and (4.7), and Lemma 4.2. Published as *Communications in Mathematical Physics* 350 (2017), no. 1, 231–278, [DOI](https://doi.org/10.1007/s00220-016-2627-6).

# Bulk relaxation of the eigenvector moment flow at optimal time

Let $M_N$ be an initial matrix, which may be deterministic, let $(\boldsymbol\lambda,\mathbf u)$ evolve from it by the Dyson flows, and let $G(z)=(\mathbf u^*\boldsymbol\lambda\mathbf u-z)^{-1}$ be the Green function, with $m$ the Stieltjes transform of the semicircle law and $\zeta=\Im z$. For $\omega>\xi>0$ and a unit vector $\mathbf q\in\mathbb R^N$, write $A_1(\mathbf q,\omega,\xi,N)$ for the event that

$$|\langle\mathbf q,G(z)\mathbf q\rangle-m(z)|<N^{\xi}\Bigl(\sqrt{\tfrac{\Im m(z)}{N\zeta}}+\tfrac1{N\zeta}\Bigr),\qquad\Bigl|\tfrac1N\operatorname{Tr}G(z)-m(z)\Bigr|<\tfrac{N^{\xi}}{N\zeta}$$

for all $s\in[0,1]$ and all $z$ in the spectral domain $\mathbf S(\omega,N)=\{z=E+i\zeta:|E|\le\omega^{-1},\ N^{-1+\omega}\le\zeta\le\omega^{-1}\}$. Configurations of $n$ particles on $[\![1,N]\!]$ form $\Omega_n$, and $f_t$ is the eigenvector moment flow on $\Omega_n$ of [the moment flow page](dyson-eigenvector-flow-and-moment-flow.md). The source works in the symmetric case $\beta=1$, noting that the Hermitian case $\beta=2$ follows with notational changes.

Let $n\in\mathbb N$, let $\alpha,\varepsilon>0$ be arbitrarily small and set $t=N^{-1+\varepsilon}$, with short-range cutoff $\ell=N^\delta Nt$ for some $\delta>0$, as in [the flattened estimate](flattened-short-range-dynamics-estimate.md), whose short-range generator $\mathcal S$, semigroup $U_{\mathcal S}$, kernel $r_s$ and configuration distance $d$ are used below. There is $\omega_0>0$ such that, whenever $0<\xi<\omega<\omega_0$, the matrix path lies in $A_1(\mathbf q,\omega,\xi,N)$ and the finite-speed hypothesis below holds, a solution $f$ of the eigenvector moment flow with that initial matrix and path satisfies, for some $c,C>0$ and all large enough $N$,

$$\sup_{\boldsymbol\eta\in\Omega_n,\ \boldsymbol\eta\subset[\![\alpha N,(1-\alpha)N]\!]}|f_t(\boldsymbol\eta)-1|\le CN^{-c}.$$

The finite-speed hypothesis, the source's (7.17), is that for every small $\kappa>0$ and every small $\alpha'>0$, uniformly in configurations $\boldsymbol\eta\subset[\![\alpha'N,(1-\alpha')N]\!]$ and in $s$, $d(\boldsymbol\eta,\boldsymbol\xi)>N^{\kappa}\ell$ implies $r_s(\boldsymbol\eta,\boldsymbol\xi)<e^{-N^{\kappa/2}}$ for large enough $N$. Its exponent $\kappa$ is unrelated to the $c$ of the conclusion.

## Depends on

- [Dyson eigenvector flow and the Bourgade–Yau eigenvector moment flow](dyson-eigenvector-flow-and-moment-flow.md)
- [Flattened short-range dynamics estimate](flattened-short-range-dynamics-estimate.md), for the short-range generator, its semigroup, the kernel $r_s$ and the distance $d$
- [Stieltjes transform and inversion](../spectral-laws-and-dyson-bm/stieltjes-transform-and-inversion.md), for $m$ and the resolvent
- [Wigner's semicircle law](../semicircle-law.md), the law whose Stieltjes transform $m$ is

## Proof depends on

- [Duality and reversibility of the eigenvector moment flow](eigenvector-moment-flow-duality-and-reversibility.md), for the averaging step.
- [Isotropic local semicircle law](../local-laws-and-rigidity/isotropic-local-semicircle-law.md), for $G$ and $m$, which the proof uses through the event $A_1$.
- [Flattened short-range dynamics estimate](flattened-short-range-dynamics-estimate.md), the input that makes the time scale $N^{-1+\varepsilon}$ possible.
- The source's approximation of the global dynamics by the short-range one, $\|(U_{\mathcal B}(0,s)-U_{\mathcal S}(0,s))\delta_{\boldsymbol\eta}\|_1\le CNs/\ell$, where $U_{\mathcal B}$ is the semigroup of the full generator $\mathcal B$ and $U_{\mathcal S}$ that of its short-range part, its one-particle maximum-principle inequality, and the induction on the number of particles.

## Expansion

Break the proof down: state the short-range approximation of the dynamics, the one-particle maximum-principle inequality, and the induction on $n$ that carries them to configurations of $n$ particles in the bulk.

## Sources

- P. Bourgade and H.-T. Yau, *The eigenvector moment flow and local quantum unique ergodicity*, read in [arXiv:1312.1301v6](https://arxiv.org/abs/1312.1301) of 10 January 2016, §7.3, Theorem 7.4 with (7.16), resting on Lemma 6.1 and Lemma 7.3, with Lemma 6.2 entering through (7.17). Published as *Communications in Mathematical Physics* 350 (2017), no. 1, 231–278, [DOI](https://doi.org/10.1007/s00220-016-2627-6).

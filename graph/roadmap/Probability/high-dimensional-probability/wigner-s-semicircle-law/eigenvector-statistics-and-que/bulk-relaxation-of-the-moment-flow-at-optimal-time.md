# Bulk relaxation of the eigenvector moment flow at optimal time

Let $H_0$ be a symmetric generalized Wigner matrix with eigenvalues $\boldsymbol\lambda_0$ and eigenbasis $\mathbf u_0$, let $(\boldsymbol\lambda,\mathbf u)$ evolve by the Dyson flows from them, and let $G(z)=(\mathbf u^*\boldsymbol\lambda\mathbf u-z)^{-1}$ be the Green function, with $m$ the Stieltjes transform of the semicircle law and $\eta=\Im z$. For $\omega>\xi>0$ and a unit vector $\mathbf q\in\mathbb R^N$, write $A_1(\mathbf q,\omega,\xi,N)$ for the event that

$$|\langle\mathbf q,G(z)\mathbf q\rangle-m(z)|<N^{\xi}\Bigl(\sqrt{\tfrac{\Im m(z)}{N\eta}}+\tfrac1{N\eta}\Bigr),\qquad\Bigl|\tfrac1N\operatorname{Tr}G(z)-m(z)\Bigr|<\tfrac{N^{\xi}}{N\eta}$$

for all $t\in[0,1]$ and all $z$ in the spectral domain of the source, and $A(\mathbf q,\omega,\xi,\nu,N)$ for the set of pairs $(H_0,\boldsymbol\lambda)$ for which $A_1$ has conditional probability greater than $1-N^{-\nu}$. The source notes that $A_1$ is contained in the rigidity event $A_2$ and the delocalization event $A_3$. Configurations of $n$ particles on $[\![1,N]\!]$ form $\Omega_n$, and $f_t$ is the eigenvector moment flow on $\Omega_n$ of [the moment flow page](dyson-eigenvector-flow-and-moment-flow.md). The source states this for a symmetric initial matrix, the case $\beta=1$; it notes that the Hermitian case $\beta=2$ follows with notational changes.

Let $n\in\mathbb N$, let $\alpha,\varepsilon>0$ be arbitrarily small and set $t=N^{-1+\varepsilon}$, with short-range cutoff $\ell=N^\delta Nt$ as in the flattened estimate. There is $\omega_0>0$ such that, whenever $0<\xi<\omega<\omega_0$, the matrix path lies in $A_1(\mathbf q,\omega,\xi,N)$ and (7.17) holds, a solution $f$ of the eigenvector moment flow with that initial matrix and path satisfies, for some $c>0$ and all large enough $N$,

$$\sup_{\boldsymbol\eta\in\Omega_n,\ \boldsymbol\eta\subset[\![\alpha N,(1-\alpha)N]\!]}|f_t(\boldsymbol\eta)-1|\le CN^{-c}.$$

Hypothesis (7.17) of the source is the finite-speed input: for small $c,\alpha>0$, uniformly in configurations $\boldsymbol\eta\subset[\![\alpha N,(1-\alpha)N]\!]$ and in $s$, $d(\boldsymbol\eta,\boldsymbol\xi)>N^c\ell$ implies $r_s(\boldsymbol\eta,\boldsymbol\xi)<e^{-N^{c/2}}$ for large $N$.

## Depends on

- [Dyson eigenvector flow and the Bourgade–Yau eigenvector moment flow](dyson-eigenvector-flow-and-moment-flow.md)
- [Duality and reversibility of the eigenvector moment flow](eigenvector-moment-flow-duality-and-reversibility.md)
- [Generalized Wigner matrices and stochastic domination](../local-laws-and-rigidity/generalized-wigner-matrix-and-stochastic-domination.md)
- [Isotropic local semicircle law](../local-laws-and-rigidity/isotropic-local-semicircle-law.md), for $G$ and $m$
- [Classical semicircle eigenvalue quantiles](../local-laws-and-rigidity/classical-semicircle-eigenvalue-quantiles.md), for the quantiles $\gamma_k$

## Proof depends on

- [Flattened short-range dynamics estimate](flattened-short-range-dynamics-estimate.md), the input that makes the time scale $N^{-1+\varepsilon}$ possible.
- [Finite speed of propagation for the eigenvector moment flow](finite-speed-of-propagation-for-the-moment-flow.md), which enters through hypothesis (7.17).
- The source's approximation of the global dynamics by the short-range one, $\|(U_{\mathcal B}(0,s)-U_{\mathcal S}(0,s))\delta_{\boldsymbol\eta}\|_1\le CNs/\ell$, its one-particle maximum-principle inequality, and the induction on the number of particles; this graph has no pages for them.

## Expansion

Break the proof down: state the short-range approximation of the dynamics, the one-particle maximum-principle inequality, and the induction on $n$ that carries them to configurations of $n$ particles in the bulk.

## Sources

- P. Bourgade and H.-T. Yau, *The eigenvector moment flow and local quantum unique ergodicity*, *Communications in Mathematical Physics* 350 (2017), no. 1, 231–278 (received 10 January 2016, accepted 19 January 2016), [DOI](https://doi.org/10.1007/s00220-016-2627-6); read in [arXiv:1312.1301v6](https://arxiv.org/abs/1312.1301) of 10 January 2016, §7.3, Theorem 7.4 with (7.16), resting on Lemma 6.1, Lemma 6.2 and Lemma 7.3. The published version's numbering and text were not checked.

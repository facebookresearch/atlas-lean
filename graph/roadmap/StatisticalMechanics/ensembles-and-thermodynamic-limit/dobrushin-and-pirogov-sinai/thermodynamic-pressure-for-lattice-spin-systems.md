# Thermodynamic pressure for lattice spin systems

For a finite-spin lattice system with an absolutely summable translation-invariant interaction, the pressure along cubes exists and is independent of the boundary condition.

Let $E$ be a finite spin space, let $\Omega=E^{\mathbb Z^d}$, and fix $\beta>0$. Call an interaction $\Phi$ translation invariant when

$$
\Phi_{\theta_jB}(\omega)=\Phi_B(\theta_{-j}\omega),
$$

where $\theta_jB=B+j$ and $(\theta_j\omega)_i=\omega_{i-j}$; this identity is required for every finite $B\Subset\mathbb Z^d$, every $j\in\mathbb Z^d$, and every $\omega\in\Omega$. Assume that $\Phi$ is absolutely summable and translation invariant. For a finite region $\Lambda\Subset\mathbb Z^d$ and boundary condition $\eta\in\Omega$, write

$$
Z^\eta_{\Lambda;\beta\Phi}
 =\sum_{\omega_\Lambda\in E^\Lambda}
   e^{-\beta H^\Phi_\Lambda(\omega_\Lambda\mid\eta_{\Lambda^c})}.
$$

**Theorem (existence of lattice pressure).** For $B(n)=\{i\in\mathbb Z^d:\lVert i\rVert_\infty\le n\}$, the cube limit

$$
\psi(\Phi)
 =\lim_{n\to\infty}
  \frac1{\beta|B(n)|}\log Z^\eta_{B(n);\beta\Phi}
$$

exists and does not depend on $\eta$.

## Depends on

- [Gibbs specifications and the general DLR equation](gibbs-specification-and-dlr-equation.md): finite-volume Hamiltonians, boundary conditions, and Gibbs specifications

## Proof depends on

- [Gibbs specifications and the general DLR equation](gibbs-specification-and-dlr-equation.md): finite-volume Gibbs kernels and DLR consistency

## Expansion

- Define, for $\Lambda\Subset\mathbb Z^d$ and a probability measure $\mu$ on $\Omega$ with marginal $\mu_\Lambda$ on $E^\Lambda$, the Shannon entropy $S_\Lambda(\mu)=-\sum_{\omega_\Lambda\in E^\Lambda}\mu_\Lambda(\omega_\Lambda)\log\mu_\Lambda(\omega_\Lambda)$ (Friedli and Velenik, 2017, (6.87), p. 297).
- Define, for probability measures $\mu,\nu$ on $\Omega$, the relative entropy $H_\Lambda(\mu\mid\nu)=\sum_{\omega_\Lambda}\mu_\Lambda(\omega_\Lambda)\log\frac{\mu_\Lambda(\omega_\Lambda)}{\nu_\Lambda(\omega_\Lambda)}$ when $\mu_\Lambda\ll\nu_\Lambda$, and $H_\Lambda(\mu\mid\nu)=+\infty$ otherwise (Friedli and Velenik, 2017, (6.88), p. 298).
- Prove that the [Gibbs specification](gibbs-specification-and-dlr-equation.md) $\pi^{\beta\Phi}$ of an absolutely summable translation-invariant interaction has a translation-invariant Gibbs measure, that is, $\mathcal G_\theta(\beta\Phi)\ne\varnothing$ (stated without proof in Friedli and Velenik, 2017, Exercise 6.22, p. 280).
- Prove that for every translation-invariant probability measure $\mu$ on $\Omega$ the limit $s(\mu)=\lim_{n\to\infty}S_{B(n)}(\mu)/|B(n)|$ exists (Friedli and Velenik, 2017, Proposition 6.75, pp. 299–300).
- Define $u_\Phi=\sum_{B\Subset\mathbb Z^d,\,B\ni0}\Phi_B/|B|$ and $r_{B(n);\Phi}=\sum_{j\in B(n)}\sum_{B\ni j,\,B\not\subset B(n)}\lVert\Phi_B\rVert_\infty$ (Friedli and Velenik, 2017, (6.95)–(6.96), pp. 300–301).
- Prove that $r_{B(n);\Phi}/|B(n)|\to0$ as $n\to\infty$ (stated without proof in Friedli and Velenik, 2017, Exercise 6.30, (6.97), p. 301).
- Prove that for every translation-invariant probability measure $\mu$ on $\Omega$, $\lim_{n\to\infty}\langle H_{B(n);\Phi}\rangle_\mu/|B(n)|=\langle u_\Phi\rangle_\mu$ (Friedli and Velenik, 2017, Proposition 6.78, pp. 300–301).
- Prove that $\sup_{\omega,\eta,\tilde\eta}\bigl|H_{B(n);\Phi}(\omega_{B(n)}\eta_{B(n)^c})-H_{B(n);\Phi}(\omega_{B(n)}\tilde\eta_{B(n)^c})\bigr|\le2r_{B(n);\Phi}$ (stated without proof in Friedli and Velenik, 2017, proof of Lemma 6.80, (6.100), p. 302).
- Prove that for a translation-invariant probability measure $\mu$ and probability measures $\nu_n,\tilde\nu_n$ on $\Omega$, the sequence $H_{B(n)}(\mu\mid\nu_n\pi^{\beta\Phi}_{B(n)})/|B(n)|$ converges if and only if $H_{B(n)}(\mu\mid\tilde\nu_n\pi^{\beta\Phi}_{B(n)})/|B(n)|$ converges, and then the limits are equal (Friedli and Velenik, 2017, Lemma 6.80, pp. 301–302).
- Prove that for $\mu\in\mathcal G_\theta(\beta\Phi)$ and $\omega\in\Omega$, $\frac1{|B(n)|}\bigl(\log Z^\omega_{B(n);\beta\Phi}-S_{B(n)}(\mu)+\beta\langle H_{B(n);\Phi}(\cdot\,\omega_{B(n)^c})\rangle_\mu\bigr)\to0$ as $n\to\infty$ (Friedli and Velenik, 2017, proof of Theorem 6.79, (6.101), p. 302).
- Prove that $\beta\psi(\Phi)=s(\mu)-\beta\langle u_\Phi\rangle_\mu$ for every $\mu\in\mathcal G_\theta(\beta\Phi)$ (Friedli and Velenik, 2017, (6.98), pp. 301–302).

## Sources

- S. Friedli and Y. Velenik, *Statistical Mechanics of Lattice Systems*, Cambridge University Press, 2017, Chapter 6, the opening finite-spin extension note on p. 247, Exercise 6.22, Propositions 6.75 and 6.78, Theorem 6.79, Lemma 6.80, and equations (6.96)–(6.101), [public Chapter 6 PDF](https://www.unige.ch/~velenik/smbook/Infinite-Volume_Measures.pdf), [doi:10.1017/9781316882603](https://doi.org/10.1017/9781316882603).

# Parisi formula for general mixed p-spin spherical models

For every mixed $p$-spin spherical model, odd interactions included and with no external field, the limiting free energy equals the infimum of the spherical Parisi functional.

For $N \ge 1$ let $S_N = \{\sigma \in \mathbb{R}^N : \|\sigma\| = \sqrt N\}$, with normalized surface measure $\lambda_N$. Let $\xi(x) = \sum_{p \ge 1} \beta_p^2 x^p$ with $\beta_p \ge 0$ and $\sum_{p \ge 1} 2^p \beta_p^2 < \infty$. The *mixed $p$-spin spherical Hamiltonian* is

$$H_N(\sigma) = \sum_{p \ge 1} \beta_p H_{N,p}(\sigma), \qquad H_{N,p}(\sigma) = \frac{1}{N^{(p-1)/2}} \sum_{1 \le i_1, \dots, i_p \le N} g_{i_1, \dots, i_p}\, \sigma_{i_1} \cdots \sigma_{i_p},$$

with i.i.d. standard Gaussian $g_{i_1, \dots, i_p}$, so that $\mathbb{E} H_N(\sigma^1) H_N(\sigma^2) = N \xi(R_{1,2})$ for the overlap $R_{1,2} = N^{-1} \sum_{i \le N} \sigma^1_i \sigma^2_i$. Its partition function is $Z_N = \int_{S_N} \exp H_N(\sigma)\, d\lambda_N(\sigma)$.

**Theorem (Chen, Theorem 1.1).** For every such mixture $\xi$,

$$\lim_{N \to \infty} \frac1N \mathbb{E} \log Z_N = \inf_x \mathcal P(x),$$

where the infimum is over all distribution functions $x$ given by triplets $(k, \mathbf m, \mathbf q)$, and $\mathcal P$ is the [Parisi functional of the spherical mixed p-spin model](spherical-mixed-p-spin-parisi-functional.md).

## Depends on

- [Parisi functional of the spherical mixed p-spin model](spherical-mixed-p-spin-parisi-functional.md)

## Proof depends on

- [Guerra's replica-symmetry-breaking bound for spherical mixed p-spin models](guerra-bound-for-spherical-mixed-p-spin-models.md): the upper bound
- [Aizenman–Sims–Starr scheme for spherical mixed p-spin models](spherical-aizenman-sims-starr-scheme.md): the lower bound, here for the perturbed Hamiltonian
- [Ghirlanda–Guerra overlap identities](../interpolation-and-cavity-methods/ghirlanda-guerra-identities.md): the identities of the asymptotic Gibbs measures under the perturbation
- [Dovbysh–Sudakov representation of weakly exchangeable overlap arrays](dovbysh-sudakov-overlap-representation.md): the asymptotic Gibbs measures generating the limiting overlap arrays
- [Panchenko's ultrametricity theorem for spin-glass overlaps](../interpolation-and-cavity-methods/panchenko-ultrametricity-theorem.md): ultrametricity of their supports
- [Ruelle probability cascades](ruelle-probability-cascades.md): the cascades that identify the discretized asymptotic Gibbs measures

## Expansion

Two functionals with $M$ cavity coordinates occur below; both are normalized per spin. Put $\theta(x) = x \xi'(x) - \xi(x)$.

*The finite Parisi functional $\mathcal P_M$.* Let $x$ be given by the triplet $(k, \mathbf m, \mathbf q)$ with $q_0 = 0$ and $q_{k+1} = 1$. Take independent centered Gaussian vectors $z_0, \dots, z_k$ in $\mathbb{R}^M$ with independent coordinates, of variance $\xi'(q_1)$ for $z_0$ and $\xi'(q_{\ell+1}) - \xi'(q_\ell)$ for $z_\ell$ with $1 \le \ell \le k$. Start from

$$X_{k+1}^M = \log \int_{S_M} \exp\Bigl(\varepsilon \cdot \sum_{0 \le \ell \le k} z_\ell\Bigr)\, d\lambda_M(\varepsilon)$$

and go down by $X_\ell^M = m_\ell^{-1} \log \mathbb{E}_\ell \exp(m_\ell X_{\ell+1}^M)$, where $\mathbb{E}_\ell$ is the expectation in $z_\ell$ and the case $m_\ell = 0$ is read as $\mathbb{E}_\ell X_{\ell+1}^M$. The number $X_0^M$ is divided by $M$ before the correction is subtracted:

$$\mathcal P_M(x) = \frac1M X_0^M - \frac12 \sum_{1 \le \ell \le k} m_\ell \bigl(\theta(q_{\ell+1}) - \theta(q_\ell)\bigr).$$

*The cavity functional $\Psi_M$.* Let $\mathcal L$ be the law of a Gram–de Finetti overlap array with unit diagonal. By the Dovbysh–Sudakov representation its off-diagonal entries are the inner products $\tau^\ell \cdot \tau^{\ell'}$ of a sample from a random measure $G$ on the unit ball of a Hilbert space. Write $\langle \cdot \rangle$ for the average over $\tau$ under $G$. Given $G$, let $z(\tau) = (z_1(\tau), \dots, z_M(\tau))$ have independent centered Gaussian coordinates with covariance $\xi'(\tau \cdot \tau')$, and let $y(\tau)$ be an independent centered Gaussian process with covariance $\theta(\tau \cdot \tau')$. Since the diagonal entries are $1$, not necessarily the squared norm $\|\tau\|^2$, the missing variances $\xi'(1) - \xi'(\|\tau\|^2)$ of each coordinate of $z$ and $\theta(1) - \theta(\|\tau\|^2)$ of $y$ are supplied by Gaussian variables that are independent for different replicas. Averaging these inside $\langle \cdot \rangle$, with $\|\varepsilon\|^2 = M$, gives

$$\Psi_M(\mathcal L) = \frac1M \mathbb{E} \log \int_{S_M} \Bigl\langle \exp\Bigl(\varepsilon \cdot z(\tau) + \frac M2 \bigl(\xi'(1) - \xi'(\|\tau\|^2)\bigr)\Bigr) \Bigr\rangle\, d\lambda_M(\varepsilon) - \frac1M \mathbb{E} \log \Bigl\langle \exp\Bigl(\sqrt M\, y(\tau) + \frac M2 \bigl(\theta(1) - \theta(\|\tau\|^2)\bigr)\Bigr) \Bigr\rangle.$$

The items to prove:

- Prove that for every $\delta > 0$ and $M \ge 1$, $\liminf_{N \to \infty} N^{-1} \mathbb{E} \log Z_N \ge M^{-1} \liminf_{N \to \infty} \sup_{u \in [1, 2]^{\mathbb{N}}} \bigl(\mathbb{E} \log \int_{S_M} \langle \exp(\varepsilon \cdot z(\sigma)) \rangle_{M, N}^-\, d\lambda_M(\varepsilon) - \mathbb{E} \log \langle \exp(\sqrt{M}\, y(\sigma)) \rangle_{M, N}^-\bigr) - \delta \xi'(1) + M^{-1} \log \nu_M(A_\delta)$ for the perturbed Gibbs measure $G_{M, N}^-$ of $H_{M, N} + H_{M, N}^{\mathrm{pert}}$ (stated without proof in Chen, 2012, arXiv:1204.5115v1, Section 3, Proposition 1, (3.1), p. 11).
- Prove that averaging over i.i.d. uniform parameters $u_p \in [1, 2]$ makes the Ghirlanda–Guerra defect $\mathbb{E}_u \Phi_{M, N}(p, n, f)$ vanish as $N \to \infty$ for every $p \ge 1$, $n \ge 2$, and monomial $f$ of $(R_{\ell, \ell'}^{M, N})_{\ell, \ell' \le n}$ (stated without proof in Chen, 2012, arXiv:1204.5115v1, Section 3, Proposition 2, (3.2), p. 11, citing M. Talagrand, *Mean-Field Models for Spin Glasses*, 2011, Theorem 12.3.1).
- Prove that for each $M \ge 1$ there exists a deterministic sequence $u^{M, N} \in [1, 2]^{\mathbb{N}}$ along which both $\lim_{N \to \infty} \Phi_{M, N}(u^{M, N}) = 0$ and $\liminf_{N \to \infty} N^{-1} \mathbb{E} \log Z_N \ge \liminf_{N \to \infty} \Lambda_{M, N}(u^{M, N}) - \delta \xi'(1) + M^{-1} \log \nu_M(A_\delta)$ hold (Chen, 2012, arXiv:1204.5115v1, Section 3, (3.3)–(3.4), p. 12).
- Prove that for each $M \ge 1$, the spherical cavity functional $\mathcal{L} \mapsto \Psi_M(\mathcal{L})$ is well-defined and continuous with respect to weak convergence of the law $\mathcal{L}$ of a Gram–de Finetti overlap array with unit diagonal (stated without proof in Chen, 2012, arXiv:1204.5115v1, Section 3, Lemma 6, p. 13).
- Prove that an asymptotic overlap array satisfying the Ghirlanda–Guerra identities is ultrametric ([Panchenko's ultrametricity theorem for spin-glass overlaps](../interpolation-and-cavity-methods/panchenko-ultrametricity-theorem.md)).
- Prove that for an ultrametric asymptotic overlap array $R^M$ satisfying the Ghirlanda–Guerra identities, the discretized arrays $R_k^M = (H_k(R_{\ell, \ell'}^M))$ with $H_k(q) = j/k$ on $[j/(k+1), (j+1)/(k+1))$ for $0\le j\le k$ and $H_k(1)=1$ are weakly exchangeable nonnegative-definite arrays satisfying the Ghirlanda–Guerra identities and converging weakly to $R^M$ (Chen, 2012, arXiv:1204.5115v1, Section 3, pp. 13–14).
- Prove that for the discretized overlap laws $\mathcal{L}_k^M$ of $R_k^M$, $\lim_{k \to \infty} \Psi_M(\mathcal{L}_k^M) = \Psi_M(\mathcal{L}^M)$ (Chen, 2012, arXiv:1204.5115v1, Section 3, (3.7), p. 14).
- Prove that the off-diagonal law of each discretized ultrametric array $R_k^M$ is generated by a Ruelle probability cascade of depth $k$, allowing collapsed levels, and that with the diagonal reset to $1$ the array satisfies $\Psi_M(\mathcal{L}_k^M) = \mathcal{P}_M(x_k^M)$, where the step distribution function $x_k^M$ is given by a triplet $(k^\ast, \mathbf{m}^{M, k}, \mathbf{q}^{M, k})$ whose size $k^\ast$ is the number of distinct atoms of $x_k^M$, at most $k + 1$ (stated without proof in Chen, 2012, arXiv:1204.5115v1, Section 3, (3.8), p. 14, citing Baffioni–Rosati and M. Talagrand, *Mean-Field Models for Spin Glasses*, 2011, Theorems 15.3.6 and 14.2.1).
- Establish a finite Lipschitz constant $C_\xi$ depending only on the mixture such that for any two step distribution functions $x, x'$ on $[0, 1]$ and every $M \ge 1$, $|\mathcal{P}_M(x) - \mathcal{P}_M(x')| \le C_\xi \int_0^1 |x(q) - x'(q)|\, dq$ (stated without proof in Chen, 2012, arXiv:1204.5115v1, Section 3, Lemma 7, (3.9), p. 14, citing M. Talagrand, *Mean-Field Models for Spin Glasses*, 2011, Theorem 14.11.2).
- Prove that for every step distribution function $x$ on $[0, 1]$, $\lim_{M \to \infty} \mathcal{P}_M(x) = \mathcal{P}(x)$ (stated without proof in Chen, 2012, arXiv:1204.5115v1, Section 1, p. 3, citing M. Talagrand, *Free energy of the spherical mean field model*, 2006, Proposition 3.1).
- Prove that $\lim_{M \to \infty} M^{-1} \log \nu_M(A_\delta) = 0$ for every $\delta > 0$ (stated without proof in Chen, 2012, arXiv:1204.5115v1, Section 2, remark after Theorem 2, p. 4).
- Prove that for every $k \ge 1$ and $\delta > 0$, $\liminf_{N \to \infty} N^{-1} \mathbb{E} \log Z_N \ge \inf_x \mathcal{P}(x) - C_\xi \int_0^1 |x^\infty(q) - x_k^\infty(q)|\, dq - \delta \xi'(1)$, where $x^\infty$ is a weak subsequential limit of the overlap distributions $(x^M)$ and $x_k^\infty = H_k(x^\infty)$ (Chen, 2012, arXiv:1204.5115v1, Section 3, proof of Theorem 1, pp. 14–15).

## Remarks

The source's claims beyond the statement above. "The quantity in the limit on the left-hand side of (1.3) is usually called the free energy of this model and the formula on the right-hand side of (1.3) is the famous Parisi formula in the spherical form, which is also known to have the Crisanti-Sommers representation [4] (see Theorem 4.1 in [16]). Of course, one may also consider the model in the present of external field and prove the equation (1.3), but for the clarity of our discussion, we will only consider the Hamiltonian of the form (1.2)." (§1). The source's abstract: "The Parisi formula for the free energy in the spherical models with mixed even $p$-spin interactions was proven in Michel Talagrand [16]." The Crisanti–Sommers form is stated in [Talagrand–Chen Parisi formula in Crisanti–Sommers form](talagrand-chen-parisi-formula-in-crisanti-sommers-form.md).

## Sources

- W.-K. Chen, "The Aizenman–Sims–Starr scheme and Parisi formula for mixed $p$-spin spherical models", *Electronic Journal of Probability* 18 (2013), no. 94, 1–14, [doi:10.1214/EJP.v18-2580](https://doi.org/10.1214/EJP.v18-2580): §1 (the model (1.1)–(1.2) and Theorem 1.1) and §3 (its proof).
- W.-K. Chen, "The Aizenman–Sims–Starr scheme and Parisi formula for mixed $p$-spin spherical models", [arXiv:1204.5115v1](https://arxiv.org/abs/1204.5115v1) (2012), read; published as *Electronic Journal of Probability* 18 (2013), no. 94, 1–14, doi:10.1214/EJP.v18-2580.

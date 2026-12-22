# Aizenman–Sims–Starr scheme for spherical mixed p-spin models

Chen's spherical Aizenman–Sims–Starr scheme bounds the lower limit of the free energy of the spherical mixed $p$-spin model from below by a cavity functional of the Gibbs measure of $N$ coordinates of a system of size $M + N$, up to errors that vanish as $\delta \to 0$ and $M \to \infty$.

For $N \ge 1$ let $S_N = \{\sigma \in \mathbb{R}^N : \|\sigma\| = \sqrt N\}$, with normalized surface measure $\lambda_N$. Let $\xi(x) = \sum_{p \ge 1} \beta_p^2 x^p$ with $\beta_p \ge 0$ and $\sum_{p \ge 1} 2^p \beta_p^2 < \infty$. The *mixed $p$-spin spherical Hamiltonian* is

$$H_N(\sigma) = \sum_{p \ge 1} \beta_p H_{N,p}(\sigma), \qquad H_{N,p}(\sigma) = \frac{1}{N^{(p-1)/2}} \sum_{1 \le i_1, \dots, i_p \le N} g_{i_1, \dots, i_p}\, \sigma_{i_1} \cdots \sigma_{i_p},$$

with i.i.d. standard Gaussian $g_{i_1, \dots, i_p}$, so that $\mathbb{E} H_N(\sigma^1) H_N(\sigma^2) = N \xi(R_{1,2})$ for the overlap $R_{1,2} = N^{-1} \sum_{i \le N} \sigma^1_i \sigma^2_i$. Its partition function is $Z_N = \int_{S_N} \exp H_N(\sigma)\, d\lambda_N(\sigma)$.

For $M, N \ge 1$ let $(z(\sigma) = (z_1(\sigma), \dots, z_M(\sigma)) : \sigma \in S_N)$ and $(y(\sigma) : \sigma \in S_N)$ be two independent families of centered Gaussian random variables, independent of all the other randomness, with

$$\mathbb{E} z_i(\sigma^1) z_{i'}(\sigma^2) = \delta_{i,i'}\, \xi'(R_{1,2}), \qquad \mathbb{E} y(\sigma^1) y(\sigma^2) = \theta(R_{1,2}), \qquad \theta(x) = x\xi'(x) - \xi(x).$$

Let $G_{M,N}$ be the Gibbs measure on $S_N$, with reference measure $\lambda_N$, of the Hamiltonian

$$H_{M,N}(\sigma) = \sum_{p \ge 1} \frac{\beta_p}{(M+N)^{(p-1)/2}} \sum_{1 \le i_1, \dots, i_p \le N} g_{i_1, \dots, i_p}\, \sigma_{i_1} \cdots \sigma_{i_p},$$

and let $\langle \cdot \rangle_{M,N}$ be its Gibbs average. Let $\nu_M$ be the standard Gaussian probability measure on $\mathbb{R}^M$ and, for $\delta > 0$, $A_\delta = \{\varepsilon \in \mathbb{R}^M : M \le \|\varepsilon\|^2 \le M(1 + \delta)\}$.

**Theorem (Chen, Theorem 2.1).** For every $\delta > 0$ and $M \ge 1$,

$$\liminf_{N \to \infty} \frac1N \mathbb{E} \log Z_N \ge \frac1M \liminf_{N \to \infty} \Bigl(\mathbb{E} \log \int_{S_M} \bigl\langle \exp \varepsilon \cdot z(\sigma) \bigr\rangle_{M,N}\, d\lambda_M(\varepsilon) - \mathbb{E} \log \bigl\langle \exp \sqrt M\, y(\sigma) \bigr\rangle_{M,N}\Bigr) - \delta \xi'(1) + \frac1M \log \nu_M(A_\delta).$$

## Depends on

None: the statement introduces every object it uses.

## Proof depends on

None.

## Expansion

- Prove that $\liminf_{N \to \infty} N^{-1} \mathbb{E} \log Z_N \ge M^{-1} \liminf_{N \to \infty} \mathbb{E} \log (Z_{M + N} / Z_N)$ for every integer $M \ge 1$ (Chen, 2013, Section 2, (2.8)).
- Prove that for every $z \in \mathbb{R}^M$ and $\delta > 0$, $\int_{A_\delta} \exp(\varepsilon \cdot z)\, d\nu_M(\varepsilon) \ge \nu_M(A_\delta) \int_{S_M} \exp(\varepsilon \cdot z)\, d\lambda_M(\varepsilon)$ (Chen, 2013, Section 2, Lemma 2.2, (2.10)).
- Prove that $\lim_{N \to \infty} \bigl(\mathbb{E} \log \bigl(\int_{S_N} \exp H_N(\sigma)\, d\lambda_N(\sigma) / \int_{S_N} \exp H_{M, N}(\sigma)\, d\lambda_N(\sigma)\bigr) - \mathbb{E} \log \langle \exp(\sqrt{M}\, y(\sigma)) \rangle_{M, N}\bigr) = 0$ (Chen, 2013, Section 2, Lemma 2.3, (2.12)).
- Prove that for every nonnegative [measurable function](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md) $f$ on $S_{M + N}$, $\int_{S_{M + N}} f(\rho)\, d\lambda_{M + N}(\rho) = \int_{A_{M, N}} F_{M, N}(\varepsilon) \int_{S_N} f(\sigma a_{M + 1}(\varepsilon), \varepsilon_1 a_1(\varepsilon), \ldots, \varepsilon_M a_M(\varepsilon))\, d\lambda_N(\sigma)\, d\varepsilon$, where $A_{M, N} = \prod_{j=1}^M [-\sqrt{M+N+1-j}, \sqrt{M+N+1-j}]$, $a_1 = 1$, $a_\ell(\varepsilon) = \prod_{j=1}^{\ell-1}(1 + (1 - \varepsilon_j^2)/(M + N - j))^{1/2}$, and $F_{M, N}(\varepsilon) = b_{M, N} \prod_{j=1}^M (1 - \varepsilon_j^2 / (M + N + 1 - j))^{(M + N - j - 2)/2}$ (stated without proof in Chen, 2013, Section 2, Lemma 2.4, (2.13)).
- Prove that $\liminf_{N \to \infty} \mathbb{E} \log \bigl(Z_{M + N} / \int_{A_\delta} F_{M, N}(\varepsilon) J_{M, N}(\varepsilon)\, d\varepsilon\bigr) \ge -M \delta \xi'(1)$ where $J_{M, N}(\varepsilon) = \int_{S_N} \exp(H_{M, N}(\sigma) + \varepsilon \cdot z(\sigma))\, d\lambda_N(\sigma)$ (Chen, 2013, Section 2, Lemma 2.5, (2.15)).
- Prove that $\liminf_{N \to \infty} \mathbb{E} \log \bigl(\int_{A_\delta} F_{M, N}(\varepsilon) J_{M, N}(\varepsilon)\, d\varepsilon / \int_{A_\delta} F_M(\varepsilon) J_{M, N}(\varepsilon)\, d\varepsilon\bigr) \ge 0$ where $F_M$ is the standard Gaussian density of $\nu_M$ (Chen, 2013, Section 2, Lemma 2.6, (2.16)).

## Remarks

The source's claims beyond the statement above. "Note that a standard large deviation result yields $\lim_{M \to \infty} M^{-1} \log \nu_M(A_\delta) = 0$ for every $\delta > 0$." "If we replace the measure space $(S_N, \lambda_N)$ by $(\Sigma_N, \mu_N)$ and ignore the error term $-\delta\xi'(1) + M^{-1} \log \nu_M(A_\delta)$ in (2.4), then Theorem 2.1 gives the A.S.S. scheme for the Ising spin glass model with general mixed $p$-spin interactions (see e.g. Section 15.8 [18])", where $\mu_N$ is the uniform probability measure on $\Sigma_N = \{-1, +1\}^N$ (§2). For the Ising model see [Aizenman–Sims–Starr extended variational cavity principle](aizenman-sims-starr-extended-variational-principle.md).

## Sources

- W.-K. Chen, "The Aizenman–Sims–Starr scheme and Parisi formula for mixed $p$-spin spherical models", *Electronic Journal of Probability* 18 (2013), no. 94, 1–14, [doi:10.1214/EJP.v18-2580](https://doi.org/10.1214/EJP.v18-2580): §1 (the model (1.1)–(1.2)) and §2, (2.1)–(2.3), Theorem 2.1 and Lemmas 2.2–2.6.

# Ghirlanda–Guerra overlap identities

In mixed $p$-spin / perturbed Sherrington–Kirkpatrick models, self-averaging of the energy density forces the asymptotic Gibbs overlap array $(R_{\ell,\ell'})$ to obey the Ghirlanda–Guerra conditional law identities for every moment $p \ge 1$.

Let $\beta > 0$ and $h \in \mathbb{R}$, and let $H_N(\sigma) = \frac{\beta}{\sqrt{N}} \sum_{1 \le i < j \le N} g_{ij}\, \sigma_i \sigma_j + h \sum_{i=1}^N \sigma_i$ on $\{-1, +1\}^N$ be the Sherrington–Kirkpatrick Hamiltonian with external field, with independent standard Gaussian couplings $g_{ij}$ (the [Sherrington–Kirkpatrick Hamiltonian](../sherrington-kirkpatrick-model/hamiltonian.md) writes the coupling term with the opposite sign, which does not change its law). Consider the perturbed Gibbs measure $G_N(\sigma) \propto \exp\bigl(H_N(\sigma) + s_N g(\sigma)\bigr)$, where the perturbation

$$
g(\sigma) = \sum_{p=1}^{\infty} 2^{-p}\, x_p\, g_p(\sigma)
$$

couples independent centered $p$-spin Gaussian processes $g_p$, independent of the couplings, with covariance $\mathbb{E}[g_p(\sigma^1) g_p(\sigma^2)] = R_{1,2}^p$, parameters $x = (x_p)_{p \ge 1} \in [1, 2]^{\mathbb{N}}$, and scale $s_N = N^\gamma$ with $1/4 < \gamma < 1/2$ (e.g. $s_N = N^{3/8}$). Because $s_N^2 / N \to 0$, the perturbation leaves the limiting free energy $F(\beta, h)$ unchanged while dominating the $O(\sqrt{N})$ free-energy fluctuations.

Write $R_{\ell, \ell'} = N^{-1} \sum_i \sigma_i^\ell \sigma_i^{\ell'}$ for the overlaps of replicas $\sigma^1, \sigma^2, \dots$ drawn independently from $G_N$, $R^n = (R_{\ell, \ell'})_{1 \le \ell, \ell' \le n}$, $\langle \cdot \rangle$ for the expectation over the replicas and $\mathbb{E}$ for the expectation over the disorder ($g_{ij}$ and the $g_p$). For an integer $n \ge 2$, a bounded measurable $f : [-1, 1]^{n \times n} \to \mathbb{R}$ and an integer $p \ge 1$, let

$$
\Delta_N(f, n, p; x) = \Bigl|\, \mathbb{E}\langle f(R^n)\, R_{1, n+1}^p \rangle - \frac{1}{n}\, \mathbb{E}\langle f(R^n) \rangle\, \mathbb{E}\langle R_{1,2}^p \rangle - \frac{1}{n} \sum_{\ell=2}^{n} \mathbb{E}\langle f(R^n)\, R_{1, \ell}^p \rangle \Bigr|.
$$

**Theorem (Ghirlanda–Guerra, 1998; Panchenko, 2013).**

1. For every $n \ge 2$, every bounded measurable $f$ and every $p \ge 1$, $\lim_{N \to \infty} \mathbb{E}_x\, \Delta_N(f, n, p; x) = 0$, where $\mathbb{E}_x$ averages over $x$ with independent coordinates uniform on $[1, 2]$.
2. Consequently there is a deterministic sequence $x^{(N)} \in [1, 2]^{\mathbb{N}}$ with $\Delta_N(f, n, p; x^{(N)}) \to 0$ for all $n \ge 2$, $p \ge 1$ and continuous $f$. Along it, every subsequential limit in distribution $(R_{\ell, \ell'})_{\ell, \ell' \ge 1}$ of the overlap arrays under $\mathbb{E} G_N^{\otimes \infty}$ satisfies the *Ghirlanda–Guerra identities*: for every $n \ge 2$, every bounded measurable $f : [-1, 1]^{n \times n} \to \mathbb{R}$ and every $p \ge 1$,

$$
\mathbb{E}\big[f(R^n)\, R_{1, n+1}^p\big] = \frac{1}{n}\, \mathbb{E}[f(R^n)]\, \mathbb{E}[R_{1,2}^p] + \frac{1}{n} \sum_{\ell=2}^{n} \mathbb{E}\big[f(R^n)\, R_{1, \ell}^p\big].
$$

Equivalently, conditionally on $R^n$, the law of $R_{1, n+1}$ is the mixture $\frac{1}{n} \zeta + \frac{1}{n} \sum_{\ell=2}^n \delta_{R_{1, \ell}}$, where $\zeta$ is the marginal law of $R_{1,2}$.

## Depends on

- [Sherrington–Kirkpatrick Hamiltonian](../sherrington-kirkpatrick-model/hamiltonian.md): the SK Hamiltonian
- [Gaussian integration by parts and spin-glass interpolation derivative](gaussian-integration-by-parts-and-sk-interpolation.md): Gaussian integration by parts expressing $\mathbb{E}\langle H_{N,p} f \rangle$ in terms of overlaps
- [Guerra–Toninelli superadditivity and existence of the SK free-energy limit](guerra-toninelli-superadditivity-and-free-energy-limit.md): existence of the limiting free energy

## Proof depends on

- [Gaussian integration by parts and spin-glass interpolation derivative](gaussian-integration-by-parts-and-sk-interpolation.md): Gaussian integration by parts on the $p$-spin perturbation $H_{N,p}$
- [Guerra–Toninelli superadditivity and existence of the SK free-energy limit](guerra-toninelli-superadditivity-and-free-energy-limit.md): existence of the limiting free energy, used with convexity in $x_p$
- [Concentration of Lipschitz functions of Gaussian variables](../../../Probability/concentration-inequalities/sub-exponential-variables-and-bernstein-s-inequa/lipschitz-concentration-std-gaussian.md): Gaussian concentration of the perturbed free energy, giving $L^1$ self-averaging of $H_{N,p}/N$

## Sources

- S. Ghirlanda and F. Guerra, "General properties of overlap probability distributions in disordered spin systems. Towards Parisi ultrametricity", *Journal of Physics A* 31 (1998), 9149–9155, [doi:10.1088/0305-4470/31/46/006](https://doi.org/10.1088/0305-4470/31/46/006).
- D. Panchenko, *The Sherrington–Kirkpatrick Model*, Springer, 2013, Chapter 2, Theorem 2.13 and §3.2, [doi:10.1007/978-1-4614-6289-7](https://doi.org/10.1007/978-1-4614-6289-7).
- D. Panchenko, "The Sherrington–Kirkpatrick model: an overview", *Journal of Statistical Physics* 149 (2012), 362–383, equations (57)–(67) (the form stated above), [arXiv:1211.1094](https://arxiv.org/abs/1211.1094).

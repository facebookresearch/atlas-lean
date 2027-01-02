# Laplace-transform bounds on the variance of the time-integrated AKPZ nonlinearity

For the rescaled stationary 2D AKPZ equation with Fourier cutoff $N$, the weighted Laplace transform of the second moment of the time integral of the nonlinearity tested against a real $\varphi$ is, for $\mu/N^2$ small enough, at most a constant times $\mu^{-1} L^N(\mu, 0)^{1/2} (\log L^N(\mu, 0))^{5+\delta} \|\varphi\|^2_{L^2}$, and is bounded below, for $0 < \mu \le N^2$, by an explicit sum over the Fourier modes $|j|^2 \le \mu$ of $\varphi$ that involves the truncated series $\mathrm{LB}^N_k$.

Let $\lambda > 0$ and let $N \ge 1$ be an integer, and let $h^N$ be the solution, stationary modulo constants, on $\mathbb{T}^2 = (\mathbb{R}/2\pi\mathbb{Z})^2$ of the regularized AKPZ equation with Fourier cutoff $N$, started from a Gaussian free field, as in [the iterative bounds on the resolvent operators](iterative-diagonal-bounds-on-akpz-resolvent-operators.md) (the [regularized 2D AKPZ equation](critical-2d-stochastic-burgers-and-anisotropic-kpz-equations.md) on $\mathbb{T}^2_N$, diffusively rescaled). For real-valued $\varphi \in L^2(\mathbb{T}^2)$, whose mean may be nonzero, and $t \ge 0$ let

$$
B^N_\varphi(t) = \int_0^t \lambda\, \big\langle \tilde{\mathcal{N}}^N(h^N(s)), \varphi \big\rangle_{L^2(\mathbb{T}^2)}\, ds, \qquad \tilde{\mathcal{N}}^N(h) = \Pi_N\big((\Pi_N \partial_1 h)^2 - (\Pi_N \partial_2 h)^2\big),
$$

and, for $\mu > 0$, $\mathcal{B}^N_\varphi(\mu) = \mu \int_0^\infty e^{-\mu t}\, \mathbb{E}\big[B^N_\varphi(t)^2\big]\, dt$, the expectation being over the noise and the Gaussian initial field, under which the nonzero Fourier modes of $h^N$ are stationary (the spatial mean is not, and the nonlinearity does not see it). Write $\hat\varphi(j) = \frac{1}{2\pi}\int_{\mathbb{T}^2} \varphi(x)\, e^{-i j \cdot x}\, dx$ for $j \in \mathbb{Z}^2$, $L^N(\mu, 0) = L(\mu/N^2, 0) = 1 + \lambda^2 \log(1 + N^2/\mu)$ and $\mathrm{LB}^N_k(x, z) = \mathrm{LB}_k(x/N^2, z)$, where $L$, $\mathrm{LB}_k$, $z_k$ and $f_k$ are the functions of [the iterative bounds](iterative-diagonal-bounds-on-akpz-resolvent-operators.md) and $c^+_{2k+1} > 1$ are the constants whose existence that theorem (Theorem 3.4) asserts; $z_k$ depends on $\lambda$ through its factor $\lambda^2 \vee 1$, and $f_k$ and $c^+_{2k+1}$ depend on $\lambda$ through $z_k$ and the constant $K_2$ there. All this is for a fixed $\delta > 0$ that the source leaves implicit in the lower bound.

**Proposition (Cannizzaro–Erhard–Toninelli, Proposition 3.13).** Let $\varphi \in L^2(\mathbb{T}^2)$ be real-valued.

- *(Upper bound.)* For every $\delta > 0$ there are constants $c_\delta > 0$ and $m_\delta \in (0, 1]$, depending also on $\lambda$, such that for all integers $N \ge 1$ and all $0 < \mu \le m_\delta N^2$,

    $$
    \mathcal{B}^N_\varphi(\mu) \le \frac{c_\delta}{\mu}\, \big[L^N(\mu, 0)\big]^{1/2} \big(\log L^N(\mu, 0)\big)^{5+\delta}\, \|\varphi\|^2_{L^2(\mathbb{T}^2)}.
    $$

- *(Lower bound.)* There is a constant $C = C(\lambda, \delta) > 0$ such that for all integers $N \ge 1$, all integers $k \ge 1$, and all $0 < \mu \le N^2$,

    $$
    \mathcal{B}^N_\varphi(\mu) \ge \frac{1}{C \mu} \sum_{j \in \mathbb{Z}^2,\ |j|^2 \le \mu} \frac{|\hat\varphi(j)|^2\, \Big[\mathrm{LB}^N_k\big((\mu + \tfrac12 |j|^2) \vee 1, z_{2k+2}(2)\big) - f_{2k+1}(2)\Big]}{c^+_{2k+1} f_{2k+1}(2) + \frac{|j|^2}{\mu}\, \mathrm{LB}^N_k\big(4\mu, z_{2k+1}(2)\big)}.
    $$

## Depends on

- [Iterative diagonal bounds on the AKPZ resolvent operators $\mathcal{H}^N_k$](iterative-diagonal-bounds-on-akpz-resolvent-operators.md)
- [Ultraviolet-regularized critical 2D stochastic Burgers and anisotropic KPZ equations](critical-2d-stochastic-burgers-and-anisotropic-kpz-equations.md)

## Proof depends on

- [Iterative diagonal bounds on the AKPZ resolvent operators $\mathcal{H}^N_k$](iterative-diagonal-bounds-on-akpz-resolvent-operators.md)
- [Finite-chaos truncated generator and alternating continued-fraction resolvent bounds](truncated-generator-resolvent-and-recursive-bounds.md)

## Expansion

The proof (Section 3.3, pp. 35–37) writes $\mathcal{B}^N_\varphi(\mu) = \frac{2}{\mu}\langle \mathfrak{n}^N_\varphi, (\mu - \mathcal{L}^N)^{-1}\mathfrak{n}^N_\varphi \rangle$ for the second-chaos vector $\mathfrak{n}^N_\varphi$ of (3.4), equation (3.3), which the source takes from Cannizzaro–Erhard–Schönbauer, Lemma 5.1. It truncates the resolvent by Lemma 3.1, bounds $\mathcal{H}^N_{2k+2}$ from below and $\mathcal{H}^N_{2k+1}$ from above by Theorem 3.4, bounds $-\mathcal{A}^N_+(\mu - \mathcal{L}_0)^{-1}\mathcal{A}^N_-$ on the second chaos by Lemmas 3.11 and 3.12 (pp. 32–34), and evaluates the resulting Fourier sums as in the proofs of Lemmas 3.8 and 3.9; the upper bound then takes $k = \lfloor \tfrac12 \log L^N(\mu, 0) \rfloor$, (3.67), which has to be at least $1$. This holds when $\mu/N^2$ is small enough and is why the upper bound is stated for such $\mu$ only: for fixed $N$ and $\mu \to \infty$ the left side can be of order $\mu^{-2}$, while the right side is much smaller. A good expansion gives (3.3) and Lemmas 3.11 and 3.12 pages with their hypotheses.

## Sources

- G. Cannizzaro, D. Erhard, and F. Toninelli, *The stationary AKPZ equation: logarithmic superdiffusivity*, Comm. Pure Appl. Math. 76 (2023), 3044–3103, [Wiley](https://doi.org/10.1002/cpa.22108). Locators use the numbering and pages of arXiv:2007.12203v3: the rescaled equation (2.2) (p. 12), the time integral (3.1)–(3.2) (p. 15), the Laplace transform (3.3)–(3.4) (p. 16), Proposition 3.13 with (3.62)–(3.63) (pp. 34–35) and its proof (pp. 35–37), the Fourier conventions in the Notation paragraph of Section 1 (p. 11).

# Internal information complexity lower-bounds amortized communication

Let $\mathcal{X}$, $\mathcal{Y}$ and $\mathcal{Z}$ be finite sets, $f : \mathcal{X} \times \mathcal{Y} \to \mathcal{Z}$, $\mu$ a probability distribution on $\mathcal{X} \times \mathcal{Y}$, $n \ge 1$ and $0 < \rho < 1$. Let $\pi$ be a protocol that computes $n$ copies of $f$ with error $\rho$ in each coordinate under $\mu$ and has $\mathrm{CC}(\pi) = D^\mu_{\rho, n}(f)$ ([Distributional complexity of many copies with per-coordinate error](distributional-complexity-of-many-copies-with-per-coordinate-error.md)). Then there is a protocol $\tau$ that computes $f$ with error $\rho$ under $\mu$, with $\mathrm{CC}(\tau) = \mathrm{CC}(\pi)$ and

$$\mathrm{IC}_\mu(\tau) \le \frac{\mathrm{IC}_{\mu^n}(\pi)}{n} \le \frac{D^\mu_{\rho, n}(f)}{n},$$

where $\mu^n$ is the distribution of $n$ independent pairs drawn from $\mu$ and $\mathrm{IC}$ is the [internal information cost](internal-information-cost-of-a-protocol.md). In particular the [internal information complexity](internal-information-complexity-of-a-function.md) satisfies $\mathrm{IC}_\mu(f, \rho) \le D^\mu_{\rho, n}(f) / n$ for every $n \ge 1$.

## Depends on

- [Internal information cost of a protocol](internal-information-cost-of-a-protocol.md)
- [Internal information complexity of a function](internal-information-complexity-of-a-function.md)
- [Distributional complexity of many copies with per-coordinate error](distributional-complexity-of-many-copies-with-per-coordinate-error.md)

## Proof depends on

- [Internal information cost is at most communication](internal-information-cost-is-at-most-communication.md)

## Sources

- M. Braverman and A. Rao, "Information equals amortized communication", *IEEE Transactions on Information Theory* 60(10):6058–6069, 2014, <https://doi.org/10.1109/TIT.2014.2347282> (conference version in FOCS 2011, pp. 748–757); read in the authors' full version dated January 30, 2013, <https://homes.cs.washington.edu/~anuprao/pubs/roundcompressfull.pdf>, whose numbering the locators follow: Theorem 3.17 and its proof ($\tau$ embeds the input in a uniformly random coordinate $J$ of $\pi$, the parties sampling the other coordinates' inputs publicly and privately), with Lemma 3.14 for the last inequality; the consequence for $\mathrm{IC}_\mu(f, \rho)$ is the first direction of the proof of Theorem 6.2. The same paper is arXiv:1106.3595v1, <https://arxiv.org/abs/1106.3595v1>, which numbers Claim 6.1 and Theorem 6.2 as Claim 6.2 and Theorem 6.3.

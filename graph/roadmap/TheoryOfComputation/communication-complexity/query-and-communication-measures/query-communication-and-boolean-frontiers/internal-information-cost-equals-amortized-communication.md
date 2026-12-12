# Braverman–Rao theorem: internal information cost equals amortized communication

Let $\mathcal{X}$, $\mathcal{Y}$ and $\mathcal{Z}$ be finite sets, $f : \mathcal{X} \times \mathcal{Y} \to \mathcal{Z}$ (for instance a Boolean function, $\mathcal{Z} = \{0, 1\}$), $\mu$ a probability distribution on $\mathcal{X} \times \mathcal{Y}$ and $0 < \rho < 1$. Then the limit below exists, and the amortized communication complexity of $f$ equals its internal information complexity:

$$\lim_{n \to \infty} \frac{D^\mu_{\rho, n}(f)}{n} = \mathrm{IC}_\mu(f, \rho).$$

Here $D^\mu_{\rho, n}(f)$ is the least communication of a protocol that computes $f$ on $n$ independent pairs of inputs drawn from $\mu$ with error at most $\rho$ in each coordinate ([Distributional complexity of many copies with per-coordinate error](distributional-complexity-of-many-copies-with-per-coordinate-error.md)), and $\mathrm{IC}_\mu(f, \rho)$ is the infimum of $I(\Pi; X \mid Y) + I(\Pi; Y \mid X)$ over the protocols computing $f$ with error at most $\rho$ under $\mu$, $\Pi$ their transcript ([Internal information cost of a protocol](internal-information-cost-of-a-protocol.md)).

## Depends on

- [Internal information cost of a protocol](internal-information-cost-of-a-protocol.md)
- [Distributional complexity of many copies with per-coordinate error](distributional-complexity-of-many-copies-with-per-coordinate-error.md)

## Proof depends on

- [Internal information complexity lower-bounds amortized communication](internal-information-complexity-lower-bounds-amortized-communication.md)
- [Amortized communication is at most internal information complexity](amortized-communication-is-at-most-internal-information-complexity.md)

## Background

- [BJKS information-complexity direct-sum lower bound for disjointness](bjks-information-complexity-disjointness.md): Direct-sum information-cost lower bound for set disjointness.

## Sources

- M. Braverman and A. Rao, "Information equals amortized communication", *IEEE Transactions on Information Theory* 60(10):6058–6069, 2014, <https://doi.org/10.1109/TIT.2014.2347282> (conference version in FOCS 2011, pp. 748–757); read in the authors' full version dated January 30, 2013, <https://homes.cs.washington.edu/~anuprao/pubs/roundcompressfull.pdf>, whose numbering the locators follow: Theorem 2.3 (Section 2.1) and Theorem 6.2 with its proof (Section 6.2).

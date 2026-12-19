# Internal information complexity of a function

Let $\mathcal{X}$, $\mathcal{Y}$ and $\mathcal{Z}$ be finite sets, $f : \mathcal{X} \times \mathcal{Y} \to \mathcal{Z}$, $\mu$ a probability distribution on $\mathcal{X} \times \mathcal{Y}$ with $(X, Y)$ distributed according to $\mu$, and $0 < \rho < 1$. Protocols and their [internal information cost](internal-information-cost-of-a-protocol.md) $\mathrm{IC}_\mu(\pi)$ are as in [Internal information cost of a protocol](internal-information-cost-of-a-protocol.md). A protocol $\pi$ *computes $f$ with error $\rho$ under $\mu$* when its output differs from $f(X, Y)$ with probability at most $\rho$, over $(X, Y)$ and the protocol's randomness. The *internal information complexity* of $f$ is the infimum

$$\mathrm{IC}_\mu(f, \rho) = \inf \bigl\{ \mathrm{IC}_\mu(\pi) : \pi \text{ computes } f \text{ with error } \rho \text{ under } \mu \bigr\},$$

which need not be attained by any protocol.

## Depends on

- [Internal information cost of a protocol](internal-information-cost-of-a-protocol.md)

## Sources

- M. Braverman and A. Rao, "Information equals amortized communication", *IEEE Transactions on Information Theory* 60(10):6058–6069, 2014, <https://doi.org/10.1109/TIT.2014.2347282> (conference version in FOCS 2011, pp. 748–757); read in the authors' full version dated January 30, 2013, <https://homes.cs.washington.edu/~anuprao/pubs/roundcompressfull.pdf>, whose numbering the locators follow: Section 1 (the internal information cost $\mathrm{IC}^i_\mu(f, \rho)$) and Section 6.2 (the infimum). The same paper is arXiv:1106.3595v1, <https://arxiv.org/abs/1106.3595v1>, which numbers Claim 6.1 and Theorem 6.2 as Claim 6.2 and Theorem 6.3.

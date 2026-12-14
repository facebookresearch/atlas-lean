# Internal information cost is at most communication

Let $\mathcal{X}$, $\mathcal{Y}$ and $\mathcal{Z}$ be finite sets and $\mu$ a probability distribution on $\mathcal{X} \times \mathcal{Y}$. For every protocol $\pi$, the [internal information cost](internal-information-cost-of-a-protocol.md) of $\pi$ under $\mu$ is at most its communication complexity:

$$\mathrm{IC}_\mu(\pi) \le \mathrm{CC}(\pi).$$

## Depends on

- [Internal information cost of a protocol](internal-information-cost-of-a-protocol.md)

## Sources

- M. Braverman and A. Rao, "Information equals amortized communication", *IEEE Transactions on Information Theory* 60(10):6058–6069, 2014, <https://doi.org/10.1109/TIT.2014.2347282> (conference version in FOCS 2011, pp. 748–757); read in the authors' full version dated January 30, 2013, <https://homes.cs.washington.edu/~anuprao/pubs/roundcompressfull.pdf>, whose numbering the locators follow: Lemma 3.14, with Lemma 3.13 for public randomness. The same paper is arXiv:1106.3595v1, <https://arxiv.org/abs/1106.3595v1>, which numbers Claim 6.1 and Theorem 6.2 as Claim 6.2 and Theorem 6.3.

# Distributional complexity of many copies with per-coordinate error

Let $\mathcal{X}$, $\mathcal{Y}$ and $\mathcal{Z}$ be finite sets, $f : \mathcal{X} \times \mathcal{Y} \to \mathcal{Z}$, $\mu$ a probability distribution on $\mathcal{X} \times \mathcal{Y}$, $n \ge 1$ and $0 < \rho < 1$. Protocols and their communication complexity $\mathrm{CC}$ are as in [Internal information cost of a protocol](internal-information-cost-of-a-protocol.md), public randomness allowed. Consider protocols in which Alice receives $(x_1, \dots, x_n) \in \mathcal{X}^n$, Bob receives $(y_1, \dots, y_n) \in \mathcal{Y}^n$ and the output is $(z_1, \dots, z_n) \in \mathcal{Z}^n$. Such a protocol *computes $n$ copies of $f$ with error $\rho$ in each coordinate under $\mu$* when, for pairs $(X_1, Y_1), \dots, (X_n, Y_n)$ drawn independently from $\mu$,

$$\Pr\bigl[z_i \ne f(X_i, Y_i)\bigr] \le \rho \qquad \text{for every } i = 1, \dots, n,$$

the probability being over the inputs and the protocol's randomness; the coordinates may fail together. $D^\mu_{\rho, n}(f)$ is the least communication complexity of such a protocol. The *amortized communication complexity* of $f$ is

$$\mathrm{AC}(f^\mu_\rho) = \lim_{n \to \infty} \frac{D^\mu_{\rho, n}(f)}{n}$$

when the limit exists.

## Remarks

The source's claims beyond the statement above. Braverman and Rao write: "Note that computing $n$ copies of $f$ with error $\rho$ in each coordinate is in general an easier task than computing $n$ copies of $f$ with probability of success $1 - \rho$ for all copies." and "It is trivial to see in this case that $D^\mu_{\rho,n}(f) \le n \cdot D^\mu_\rho(f)$." (Section 6.2), where $D^\mu_\rho(f)$ is the least communication of a deterministic protocol computing one copy with error $\rho$ under $\mu$ (Definition 3.11); for Boolean $f$ it is the [distributional communication complexity](../../randomized-communication-protocols/dist-complexity.md).

## Depends on

- [Internal information cost of a protocol](internal-information-cost-of-a-protocol.md)

## Sources

- M. Braverman and A. Rao, "Information equals amortized communication", *IEEE Transactions on Information Theory* 60(10):6058–6069, 2014, <https://doi.org/10.1109/TIT.2014.2347282> (conference version in FOCS 2011, pp. 748–757); read in the authors' full version dated January 30, 2013, <https://homes.cs.washington.edu/~anuprao/pubs/roundcompressfull.pdf>, whose numbering the locators follow: Section 1 (the amortized communication complexity), Definition 3.16 and Section 6.2. The same paper is arXiv:1106.3595v1, <https://arxiv.org/abs/1106.3595v1>, which numbers Claim 6.1 and Theorem 6.2 as Claim 6.2 and Theorem 6.3.

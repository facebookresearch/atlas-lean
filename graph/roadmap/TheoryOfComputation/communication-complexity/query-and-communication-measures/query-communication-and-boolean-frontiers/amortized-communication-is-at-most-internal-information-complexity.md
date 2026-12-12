# Amortized communication is at most internal information complexity

Let $\mathcal{X}$, $\mathcal{Y}$ and $\mathcal{Z}$ be finite sets, $f : \mathcal{X} \times \mathcal{Y} \to \mathcal{Z}$, $\mu$ a probability distribution on $\mathcal{X} \times \mathcal{Y}$ and $0 < \rho < 1$. For every $\delta > 0$ there is $n_0$ such that

$$\frac{D^\mu_{\rho, n}(f)}{n} < \mathrm{IC}_\mu(f, \rho) + \delta \qquad \text{for all } n \ge n_0,$$

where $D^\mu_{\rho, n}(f)$ is the [distributional complexity of $n$ copies with error $\rho$ in each coordinate](distributional-complexity-of-many-copies-with-per-coordinate-error.md) and $\mathrm{IC}_\mu(f, \rho)$ the [internal information complexity](internal-information-cost-of-a-protocol.md).

## Depends on

- [Internal information cost of a protocol](internal-information-cost-of-a-protocol.md)
- [Distributional complexity of many copies with per-coordinate error](distributional-complexity-of-many-copies-with-per-coordinate-error.md)

## Proof depends on

- [Sampling a distribution known to one party at divergence cost](sampling-a-distribution-known-to-one-party-at-divergence-cost.md)

## Expansion

The proof compresses $n$ parallel runs of a protocol of low internal information cost. Break it into:

1. *Continuity in the error* (Claim 6.1): $\lim_{\alpha \to \rho} \mathrm{IC}_\mu(f, \alpha) = \mathrm{IC}_\mu(f, \rho)$, by running a protocol with probability $1 - \varepsilon$ and, with probability $\varepsilon$, the trivial protocol in which the players exchange their inputs; so some $\alpha < \rho$ has $\mathrm{IC}_\mu(f, \alpha) < \mathrm{IC}_\mu(f, \rho) + \delta/4$.
2. *Correlated pointer jumping* (Section 5): define $k$-round instances, in which each party knows its own distribution on the children of each node, and their divergence cost; prove Theorem 5.1, that repeating the protocol of Theorem 4.1 along a path samples it with the correct distribution, except on an event of probability less than $k\varepsilon$, with communication at most $D(T) + 2k \log(1/\varepsilon) + 5\sqrt{k\,D(T)} + 9k$ on the sampled path $T$.
3. *Divergence cost equals information* (Lemma 5.2): the instance $F_\pi(x, y, r)$ that a protocol $\pi$ defines has expected divergence cost $\mathrm{IC}_\mu(\pi)$.
4. *Parallel copies* (proof of Theorem 6.2, second direction): run $n$ copies of a protocol $\pi$ of error less than $\alpha$ in $\mathrm{CC}(\pi)$ rounds; their divergence costs add, so by the central limit theorem the divergence cost of the sampled path exceeds $n(\mathrm{IC}_\mu(\pi) + \delta/4)$ with probability less than $(\rho - \alpha)/2$; simulate with Theorem 5.1 at $\varepsilon = (\rho - \alpha)/2$ and truncate the communication, which keeps the error in each coordinate below $\rho$ and the communication per copy below $\mathrm{IC}_\mu(f, \rho) + \delta$ for large $n$.

## Sources

- M. Braverman and A. Rao, "Information equals amortized communication", *IEEE Transactions on Information Theory* 60(10):6058–6069, 2014, <https://doi.org/10.1109/TIT.2014.2347282> (conference version in FOCS 2011, pp. 748–757); read in the authors' full version dated January 30, 2013, <https://homes.cs.washington.edu/~anuprao/pubs/roundcompressfull.pdf>, whose numbering the locators follow: Section 6.2, proof of Theorem 6.2 (the direction $\mathrm{AC}(f^\mu_\rho) \le \mathrm{IC}^i_\mu(f, \rho)$), with Claim 6.1, Section 5 (Theorem 5.1 and Lemma 5.2) and Theorem 4.1.

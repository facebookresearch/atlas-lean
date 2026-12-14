# Sampling a distribution known to one party at divergence cost

Let $\mathcal{U}$ be a finite set. Suppose player A is given a probability distribution $P$ on $\mathcal{U}$ (as the probabilities of its points) and player B a probability distribution $Q$ on $\mathcal{U}$, and let

$$D(P \,\|\, Q) = \sum_{u \in \mathcal{U}} P(u) \log_2 \frac{P(u)}{Q(u)},$$

with $0 \log_2(0/q) = 0$, and $D(P \,\|\, Q) = \infty$ (the bound then being vacuous) when $P(u) > 0 = Q(u)$ for some $u$, be the relative entropy (Kullback–Leibler divergence) of $P$ from $Q$. For every $\varepsilon \in (0, 1)$ there is a public-coin protocol whose expected communication is at most

$$D(P \,\|\, Q) + 2 \log_2 (1/\varepsilon) + O\Bigl(\sqrt{D(P \,\|\, Q)} + 1\Bigr)$$

bits, with an absolute constant in the $O$, such that at its end player A outputs an element $a$ distributed according to $P$, and player B outputs an element $b$ with $\Pr[b = u \mid a = u] > 1 - \varepsilon$ for every $u \in \mathcal{U}$ with $P(u) > 0$. The protocol needs no prior knowledge of $D(P \,\|\, Q)$.

## Remarks

The source's claims beyond the statement above. Braverman and Rao write: "The sampling method we show is different from the “Correlated Sampling” technique used in work on parallel repetition [Hol07, Rao08] and in the previous paper on compression [BBCR10]. In those contexts it was guaranteed that the input distributions $P, Q$ are close in statistical distance. In this case, the sampling can be done without any communication." (Section 2.2). That technique is [Holenstein's correlated sampling](../../../../ComputerScience/randomized-algorithms/correlated-sampling/correlated-sampling-shared-seed.md).

## Sources

- M. Braverman and A. Rao, "Information equals amortized communication", *IEEE Transactions on Information Theory* 60(10):6058–6069, 2014, <https://doi.org/10.1109/TIT.2014.2347282> (conference version in FOCS 2011, pp. 748–757); read in the authors' full version dated January 30, 2013, <https://homes.cs.washington.edu/~anuprao/pubs/roundcompressfull.pdf>, whose numbering the locators follow: Theorem 2.1 (Section 2.1), proved in Section 4 from the stronger Theorem 4.1, whose bound on the communication holds for each sampled $a$; Definition 3.6 for the divergence. The same paper is arXiv:1106.3595v1, <https://arxiv.org/abs/1106.3595v1>, which numbers Claim 6.1 and Theorem 6.2 as Claim 6.2 and Theorem 6.3.

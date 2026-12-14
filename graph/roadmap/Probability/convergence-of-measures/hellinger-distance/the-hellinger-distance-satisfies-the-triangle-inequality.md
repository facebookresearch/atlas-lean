# The Hellinger distance satisfies the triangle inequality

The Hellinger distance is a metric on probability measures; in particular it satisfies the triangle inequality.

**Theorem.** For probability measures $\mu_1$, $\mu_2$ and $\mu_3$ on a Polish space,

$$
d_{\mathrm{Hell}}(\mu_1, \mu_3) \le d_{\mathrm{Hell}}(\mu_1, \mu_2) + d_{\mathrm{Hell}}(\mu_2, \mu_3),
$$

where $d_{\mathrm{Hell}}$ is the [Hellinger distance](hellinger-dist.md).

## Depends on

- [Hellinger distance](hellinger-dist.md)

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, Cambridge University Press, 2025, [doi:10.1017/9781108966351](https://doi.org/10.1017/9781108966351); read in the authors' prepublication version of August 16, 2024 (whose equation and theorem numbering matches the printed book), <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>: Section 7.1, after equation (7.5), p. 117: "Note that $H(P, Q) = \sqrt{H^2(P, Q)}$ defines a metric on the space of probability distributions: indeed, the triangle inequality follows from that of $L^2(\mu)$ for a common dominating measure." Their $H^2(P, Q) = \int (\sqrt{dP} - \sqrt{dQ})^2$ (7.5) is twice the square of $d_{\mathrm{Hell}}$, so $H = \sqrt 2\, d_{\mathrm{Hell}}$ and the inequality above is theirs divided by $\sqrt 2$.
- M. Dashti and A. M. Stuart, *The Bayesian Approach to Inverse Problems*, arXiv:1302.6989v4 (2015), in *Handbook of Uncertainty Quantification* (Springer, 2017), Section 7.2.4: "In this subsection we introduce two useful metrics on measures: the total variation distance and the Hellinger distance", stated for probability measures on a separable Banach space, with the remark "actually the considerations here apply on a Polish space but we do not need this level of generality", and Definition 7.11.

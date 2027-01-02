# Polya tree priors: conjugacy and predictive distribution

Polya tree priors are conjugate for i.i.d. sampling: the posterior is a Polya tree with Beta parameters incremented by the counts in each partition set, and the predictive probability is a product of updated Beta means.

**Theorem (Lavine; Mauldin–Sudderth–Williams).** Let $\{B_\varepsilon\}$ be a nested sequence of binary partitions of a Polish space $\mathcal{X}$ indexed by finite binary strings $\varepsilon$, with $B_\varepsilon=B_{\varepsilon0}\sqcup B_{\varepsilon1}$, generating the Borel $\sigma$-field, and let $\{\alpha_\varepsilon\}$ be positive numbers. Let $Y_\varepsilon$ be independent with $Y_\varepsilon\sim\mathrm{Beta}(\alpha_{\varepsilon0},\alpha_{\varepsilon1})$ and define the set function $P(B_{\varepsilon_1\cdots\varepsilon_m})=\prod_{j=1}^mY_{\varepsilon_1\cdots\varepsilon_{j-1}}^{[\varepsilon_j=0]}(1-Y_{\varepsilon_1\cdots\varepsilon_{j-1}})^{[\varepsilon_j=1]}$. Assume that the mean $\mu(B_\varepsilon)=E\,P(B_\varepsilon)$ extends to a countably additive probability measure on $\mathcal{X}$; then $P$ extends almost surely to a random Borel probability measure, the Pólya tree $\mathrm{PT}(\{B_\varepsilon\},\{\alpha_\varepsilon\})$. If $X_1,\dots,X_{n+1}$ are i.i.d. $P$ given $P$, then $P\mid X_1,\dots,X_n\sim\mathrm{PT}(\{B_\varepsilon\},\{\alpha_\varepsilon+n_\varepsilon\})$ with $n_\varepsilon=\#\{i\le n:X_i\in B_\varepsilon\}$, and for $\varepsilon=\varepsilon_1\cdots\varepsilon_m$

$$
\Pr(X_{n+1}\in B_\varepsilon\mid X_1,\dots,X_n)=\prod_{j=1}^{m}\frac{\alpha_{\varepsilon_1\cdots\varepsilon_j}+n_{\varepsilon_1\cdots\varepsilon_j}}{\alpha_{\varepsilon_1\cdots\varepsilon_{j-1}0}+\alpha_{\varepsilon_1\cdots\varepsilon_{j-1}1}+n_{\varepsilon_1\cdots\varepsilon_{j-1}}},
$$

where for $j=1$ the prefix $\varepsilon_1\cdots\varepsilon_0$ is the empty string and $n_\emptyset=n$. Here $[\cdot]$ is the indicator of a condition.

A generating partition alone is not enough: mass can escape along a branch whose sets shrink to the empty set, which is why the countable additivity of the mean measure is assumed. With $\alpha_{\varepsilon0}+\alpha_{\varepsilon1}=\alpha_\varepsilon$ and $\alpha_\varepsilon=c\,\nu(B_\varepsilon)$ for a probability measure $\nu$, the Pólya tree is the Dirichlet process $\mathrm{DP}(c\nu)$; other choices give priors that are absolutely continuous, see Kraft's theorem in this folder.

## Expansion

Define nested binary partitions, the tree of splitting variables and the induced random measure on the generated $\sigma$-field, including existence of a countably additive version under a mean-measure condition. Prove conjugacy at level $m$ by multiplying the likelihood $\prod_\varepsilon Y_\varepsilon^{n_{\varepsilon0}}(1-Y_\varepsilon)^{n_{\varepsilon1}}$ by the independent Beta priors, and extend to the whole tree by consistency. Derive the predictive formula as the product of posterior Beta means along the path.

## Depends on

- [Dirichlet process](../dirichlet-process/dirichlet-process.md)

## Proof depends on

- [Dirichlet process](../dirichlet-process/dirichlet-process.md)

## Sources

- M. Lavine, *Some aspects of Polya tree distributions for statistical modelling*, Annals of Statistics 20(3) (1992), 1222–1235, Section 2, <https://doi.org/10.1214/aos/1176348767>.
- R. D. Mauldin, W. D. Sudderth and S. C. Williams, *Polya trees and random distributions*, Annals of Statistics 20(3) (1992), 1203–1221, <https://doi.org/10.1214/aos/1176348766>.

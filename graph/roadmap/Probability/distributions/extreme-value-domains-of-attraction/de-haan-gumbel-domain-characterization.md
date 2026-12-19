# De Haan's characterization of the Gumbel domain of attraction

The Gumbel domain of attraction is characterized by de Haan's extended regular variation of the tail quantile function, and the mean-excess function supplies canonical norming constants.

**Theorem (de Haan).** Let $F$ be a distribution function with right endpoint $x_F\in(-\infty,\infty]$, $\bar F=1-F$, and let $U(t)=F^{\leftarrow}(1-1/t)$ for $t>1$ be its tail quantile function. The following are equivalent:

1. $F$ lies in the maximum domain of attraction of the Gumbel law $\Lambda(x)=\exp(-e^{-x})$;
2. $U$ is of extended regular variation with index $0$: there is a positive measurable function $a$ on $(1,\infty)$ with

$$
\lim_{t\to\infty}\frac{U(tx)-U(t)}{a(t)}=\log x\quad\text{for every }x>0;
$$

3. $\int_t^{x_F}\bar F(s)\,ds<\infty$ for some (hence all) $t<x_F$, and with the mean-excess function $f(t)=\int_t^{x_F}\bar F(s)\,ds/\bar F(t)$, defined for $t<x_F$,

$$
\lim_{t\uparrow x_F}\frac{\bar F(t+x f(t))}{\bar F(t)}=e^{-x}\quad\text{for every }x\in\mathbb{R}.
$$

In that case $P(M_n\le f(b_n)x+b_n)\to\Lambda(x)$ with $b_n=U(n)$, where $M_n$ is the maximum of $n$ independent observations with law $F$.

## Expansion

The proof needs three lemmas: inversion between the tail ratio condition on $\bar F$ and the extended regular variation of $U$ (generalized inverses of monotone functions), finiteness of the integrated tail in the Gumbel domain, and the representation $f(t)\sim a(t)$-type comparison showing the mean-excess function is an admissible auxiliary function. Each lemma is a self-contained real-analysis statement about monotone functions; the extended regular variation class and its uniform convergence theorem should become their own pages.

## Depends on

- [Maximum domain of attraction](../distribution-functions/extreme-value-distributions/maxima-attraction.md)

## Proof depends on

- [Maximum domain of attraction](../distribution-functions/extreme-value-distributions/maxima-attraction.md)
- [Gnedenko's characterization of maximum domains of attraction](gnedenko-max-domain-characterization.md)

## Sources

- L. de Haan, A form of regular variation and its application to the domain of attraction of the double exponential distribution, Zeitschrift für Wahrscheinlichkeitstheorie und verwandte Gebiete 17 (1971), 241-258, main theorem, <https://doi.org/10.1007/BF00536760>
- L. de Haan and A. Ferreira, Extreme Value Theory: An Introduction, Springer Series in Operations Research and Financial Engineering, Springer (2006), Chapter 1 (Limit Distributions and Domains of Attraction), <https://doi.org/10.1007/0-387-34471-3>

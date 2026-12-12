# Stable laws are the only limits of normalized i.i.d. sums

If normalized partial sums of an i.i.d. sequence converge to a nondegenerate law, that law is stable with some index alpha in (0,2], and the scaling constants are regularly varying with index 1/alpha.

**Theorem (Lévy).** Let $X_1,X_2,\dots$ be independent identically distributed real random variables with partial sums $S_n$, and suppose there are $a_n>0$ and $b_n\in\mathbb{R}$ such that $(S_n-b_n)/a_n$ converges in distribution to a nondegenerate probability measure $G$. Then $G$ is stable: there is $\alpha\in(0,2]$ such that for every $n\ge1$ and independent $Y_1,\dots,Y_n\sim G$ there is $c_n\in\mathbb{R}$ with $Y_1+\dots+Y_n\overset d=n^{1/\alpha}Y_1+c_n$. Moreover $a_n=n^{1/\alpha}\ell(n)$ for a slowly varying $\ell$. Conversely, every stable law is the limit of $(S_n-b_n)/a_n$ for some i.i.d. sequence, for instance a sequence with law $G$ itself.

## Expansion

For fixed $k$, the subsequence $S_{kn}$ splits into $k$ independent blocks distributed as $S_n$, so $(S_{kn}-b_{kn})/a_{kn}$ has two representations; the convergence-of-types theorem gives $a_{kn}/a_n\to c_k>0$ and shows $G^{*k}$ is an affine image of $G$. The multiplicativity $c_{kl}=c_kc_l$ together with monotonicity forces $c_k=k^{1/\alpha}$, and the bound $\alpha\le2$ comes from comparing with the variance or with characteristic-function behaviour at zero. Regular variation of $a_n$ follows from the existence of $\lim a_{\lfloor\lambda n\rfloor}/a_n$. Pages needed: convergence of types and the characterization of multiplicative sequences.

## Depends on

- [Stable distribution of a given index](../stable-distributions-and-domains-of-attraction/is-stable.md)
- [Domain of attraction](../stable-distributions-and-domains-of-attraction/in-domain-of-attraction.md)
- [Nondegenerate measure on the real line](../stable-distributions-and-domains-of-attraction/is-nondegenerate.md)

## Proof depends on

- [Stable distribution of a given index](../stable-distributions-and-domains-of-attraction/is-stable.md)
- [Domain of attraction](../stable-distributions-and-domains-of-attraction/in-domain-of-attraction.md)
- [Nondegenerate measure on the real line](../stable-distributions-and-domains-of-attraction/is-nondegenerate.md)
- [Stable law lies in its own domain of attraction](../stable-distributions-and-domains-of-attraction/in-domain-of-attraction-self.md)
- [Regularly varying function](../regular-variation/is-regularly-varying.md)

## Sources

- V. V. Petrov, Sums of Independent Random Variables, Ergebnisse der Mathematik und ihrer Grenzgebiete 82, Springer (1975), Chapter II (Infinitely Divisible Distributions), <https://doi.org/10.1007/978-3-642-65809-9>
- G. Samorodnitsky and M. S. Taqqu, Stable Non-Gaussian Random Processes: Stochastic Models with Infinite Variance, Chapman & Hall (1994), Chapter 1 (Stable Random Variables on the Real Line), Section 1.1, <https://doi.org/10.1201/9780203738818>

# Characterization of the domain of attraction of the normal law

A nondegenerate random variable lies in the domain of attraction of the normal law exactly when its truncated second moment is slowly varying; then its mean exists, and centring by it gives explicit norming constants.

**Theorem (Lévy, Feller, Khintchine).** Let $X,X_1,X_2,\dots$ be independent identically distributed real random variables whose law is not a point mass, with partial sums $S_n$, and let $U(x)=E[X^2\mathbf 1\{|X|\le x\}]$ for $x>0$. The following are equivalent:

1. there are $a_n>0$ and $b_n\in\mathbb{R}$ with $(S_n-b_n)/a_n\Rightarrow N(0,1)$;
2. $U$ is slowly varying at infinity: $U(tx)/U(t)\to1$ as $t\to\infty$ for every $x>0$;
3. $\lim_{x\to\infty}x^2P(|X|>x)/U(x)=0$.

In that case $E|X|<\infty$, and with $\tilde U(x)=E[(X-EX)^2\mathbf 1\{|X-EX|\le x\}]$ one may take $b_n=nEX$ and any $a_n\to\infty$ with

$$
\lim_{n\to\infty}\frac{n\,\tilde U(a_n)}{a_n^2}=1 .
$$

If $EX^2<\infty$, then $a_n=\sqrt{n\operatorname{Var}X}$ works.

## Expansion

The equivalence of 2 and 3 is a Karamata-type lemma relating a truncated moment to the tail through integration by parts. Condition 3 implies $P(|X|>x)=o(x^{-2}U(x))$ with $U$ slowly varying, hence $E|X|<\infty$; both conditions are invariant under replacing $X$ by $X-EX$, so one may assume $EX=0$. For 1 implies 3, apply the Gnedenko-Kolmogorov criterion with zero Lévy measure: $nP(|X|>\varepsilon a_n)\to0$ and $nU(\varepsilon a_n)/a_n^2\to1$. Conversely, choose $a_n$ with $n\tilde U(a_n)/a_n^2\to1$ (possible since $\tilde U$ is slowly varying) and verify the conditions of the criterion; the truncated means are $o(a_n/n)$ by condition 3. Pages needed: the truncated-moment versus tail lemma and the zero-Lévy-measure case of the general criterion.

## Depends on

- [Domain of attraction](../stable-distributions-and-domains-of-attraction/in-domain-of-attraction.md)
- [Slowly varying function](../regular-variation/is-slowly-varying.md)

## Proof depends on

- [Domain of attraction](../stable-distributions-and-domains-of-attraction/in-domain-of-attraction.md)
- [Slowly varying function](../regular-variation/is-slowly-varying.md)
- [Karamata's integral theorem](../regular-variation/karamata-integral.md)
- [Gnedenko-Kolmogorov convergence criterion for infinitesimal arrays](gnedenko-kolmogorov-convergence-criterion.md)

## Sources

- N. H. Bingham, C. M. Goldie and J. L. Teugels, Regular Variation, Encyclopedia of Mathematics and its Applications 27, Cambridge University Press (1987), Chapter 8 (Applications to Probability Theory), Section 8.3, <https://doi.org/10.1017/CBO9780511721434>
- V. V. Petrov, Sums of Independent Random Variables, Ergebnisse der Mathematik und ihrer Grenzgebiete 82, Springer (1975), Chapter IV (Theorems on Convergence to Infinitely Divisible Distributions), <https://doi.org/10.1007/978-3-642-65809-9>

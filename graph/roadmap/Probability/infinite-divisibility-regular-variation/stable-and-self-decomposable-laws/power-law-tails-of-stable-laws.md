# Power-law tail asymptotics of stable laws

A non-Gaussian stable law has power-law tails: x^alpha times each tail converges to an explicit constant determined by the scale and skewness, so absolute moments of order p exist exactly for p < alpha.

**Theorem.** Let $X$ have the stable distribution $S_\alpha(\sigma,\beta,\mu)$ with index $\alpha\in(0,2)$, scale $\sigma>0$, skewness $\beta\in[-1,1]$ and location $\mu\in\mathbb{R}$, i.e. with characteristic function $Ee^{itX}=\exp\big(-\sigma^\alpha|t|^\alpha(1-i\beta\operatorname{sgn}(t)\tan(\pi\alpha/2))+i\mu t\big)$ for $\alpha\ne1$, and $\exp\big(-\sigma|t|(1+i\beta\frac{2}{\pi}\operatorname{sgn}(t)\log|t|)+i\mu t\big)$ for $\alpha=1$. Let

$$
C_\alpha=\Big(\int_0^\infty x^{-\alpha}\sin x\,dx\Big)^{-1}=\frac{1-\alpha}{\Gamma(2-\alpha)\cos(\pi\alpha/2)}\ (\alpha\ne1),\qquad C_1=\frac{2}{\pi}.
$$

Then

$$
\lim_{x\to\infty}x^\alpha P(X>x)=C_\alpha\frac{1+\beta}{2}\sigma^\alpha,\qquad \lim_{x\to\infty}x^\alpha P(X<-x)=C_\alpha\frac{1-\beta}{2}\sigma^\alpha .
$$

Consequently, for $p>0$, $E|X|^p<\infty$ if and only if $0<p<\alpha$; in particular $X$ has infinite variance.

## Expansion

The tail limits follow from the Lévy measure of $S_\alpha(\sigma,\beta,\mu)$, which has density $c_\pm|x|^{-1-\alpha}$ on the half-lines with $c_+-c_-$ proportional to $\beta$; an infinitely divisible law with regularly varying Lévy tail has the same tail asymptotics as its Lévy measure (a subexponentiality lemma). The moment statement follows by integrating the tail. Pages needed: the Lévy measure of stable laws and the tail-equivalence lemma for infinitely divisible laws.

## Depends on

- [Stable distribution of a given index](../stable-distributions-and-domains-of-attraction/is-stable.md)
- [$\alpha$-stable Lévy processes and self-similarity](../levy-processes-and-functional-limits/alpha-stable-levy-processes-and-scaling.md)

## Proof depends on

- [Stable distribution of a given index](../stable-distributions-and-domains-of-attraction/is-stable.md)
- [$\alpha$-stable Lévy processes and self-similarity](../levy-processes-and-functional-limits/alpha-stable-levy-processes-and-scaling.md)
- [Lévy–Khintchin representation on the real line](../levy-khintchin.md)
- [Convolution-equivalent distributions](../convolution-equivalent-distributions.md)

## Sources

- G. Samorodnitsky and M. S. Taqqu, Stable Non-Gaussian Random Processes: Stochastic Models with Infinite Variance, Chapman & Hall (1994), Chapter 1, Properties 1.2.15 and 1.2.16, <https://doi.org/10.1201/9780203738818>

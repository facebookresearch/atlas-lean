# Nagaev's precise large deviations for heavy-tailed sums

For i.i.d. sums with regularly varying right tail, large deviations far beyond the normal range are caused by a single big jump: P(S_n > x) is asymptotic to n P(X > x) uniformly in x above an explicit threshold.

**Theorem (Nagaev).** Let $X,X_1,X_2,\dots$ be independent identically distributed real random variables, $S_n=X_1+\dots+X_n$, and suppose $P(X>x)=x^{-\alpha}L(x)$ for some $\alpha>1$ and slowly varying $L$, and $EX=0$ (the mean exists since $\alpha>1$ and the left tail is controlled as below).

1. If $\alpha>2$, $\sigma^2=\operatorname{Var}X<\infty$ (in particular $E(X^-)^2<\infty$) and $c>\sqrt{\alpha-2}\,\sigma$, then

$$
\lim_{n\to\infty}\ \sup_{x\ge c\sqrt{n\log n}}\ \Big|\frac{P(S_n>x)}{nP(X>x)}-1\Big|=0 .
$$

2. If $1<\alpha\le2$ and $P(X<-x)=O(P(X>x))$ as $x\to\infty$, then for every $\delta>0$ the same uniform asymptotics $P(S_n>x)\sim nP(X>x)$ hold over $x\ge\delta n$.

In both cases the asymptotics is due to one summand exceeding $x$ while the others stay moderate.

## Expansion

The lower bound comes from the event that exactly one summand exceeds $x(1+\varepsilon)$ while the sum of the others is at least $-\varepsilon x$, which has probability close to $nP(X>x)$ by the law of large numbers or the central limit theorem. The upper bound truncates summands at level $y=\varepsilon x$, applies a Fuk-Nagaev exponential bound to the truncated sum, and controls the event of two or more large summands by $n^2P(X>y)^2$. The threshold $\sqrt{(\alpha-2)n\log n}\,\sigma$ is where the Gaussian tail $e^{-x^2/(2n\sigma^2)}$ becomes negligible against $nx^{-\alpha}$. Pages needed: the Fuk-Nagaev inequality and the one-big-jump lower bound.

## Depends on

- [Regularly varying function](../regular-variation/is-regularly-varying.md)
- [Breiman's lemma and the single-big-jump principle for regularly varying sums](../multivariate-regular-variation-extremal-graphs/breiman-lemma-and-single-big-jump.md)

## Proof depends on

- [Regularly varying function](../regular-variation/is-regularly-varying.md)
- [Breiman's lemma and the single-big-jump principle for regularly varying sums](../multivariate-regular-variation-extremal-graphs/breiman-lemma-and-single-big-jump.md)
- [Potter's bound](../regular-variation/potter-upper.md)

## Sources

- S. V. Nagaev, Large deviations of sums of independent random variables, Annals of Probability 7(5) (1979), 745-789, theorems on regularly varying tails, <https://doi.org/10.1214/aop/1176994938>

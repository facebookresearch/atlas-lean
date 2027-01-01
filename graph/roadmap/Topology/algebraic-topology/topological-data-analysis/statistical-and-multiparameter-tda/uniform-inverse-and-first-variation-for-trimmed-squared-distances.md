# Uniform inverse and first variation for trimmed squared distances

Let $P$ be a compactly supported Borel probability on $\mathbb R^d$, let $X\subseteq\mathbb R^d$ be nonempty and compact and fix $0\lt m\lt1$. Take $B$ finite with $0\le\|y-x\|_2^2\le B$ for $y$ in the support of $P$ and $x\in X$. Define

$$
F_x(t)=P\{y:\|y-x\|_2^2\le t\},\qquad q_x=F_x^{-1}(m).
$$

For a distribution function $H$ of a probability on $[0,B]$, use the lower quantile $H^{-1}(u)=\inf\{t\in\mathbb R:H(t)\ge u\}$ for $0\lt u\lt1$ and put

$$
D(H)=\frac1m\int_0^m H^{-1}(u)\,du.
$$

The endpoint value at zero is immaterial. Thus $D(F_x)$ is the square of the distance to $P$ at mass $m$.

Assume $F_x$ is differentiable at $q_x$ for each $x\in X$. Suppose there are $c,\eta_0>0$ such that

$$
|F_x(q_x+u)-m|\ge c|u|\qquad (x\in X,\ |u|\le\eta_0).
$$

Let $G_x$ be any family of distribution functions of probabilities on $[0,B]$. Write $r_x=G_x^{-1}(m)$ and $e=\sup_{x\in X,\ t\in\mathbb R}|G_x(t)-F_x(t)|$. If $e\lt c\eta_0$, then for every $x\in X$,

$$
|r_x-q_x|\le\frac ec,\qquad
0\le m\bigl(D(G_x)-D(F_x)\bigr)+\int_0^{q_x}\bigl(G_x(t)-F_x(t)\bigr)\,dt\le\frac{e^2}{c}.
$$

The displacement may depend on the center, and $G_x$ may have a jump at $r_x$.

## Depends on

- [Distance-to-a-measure function](distance-to-a-measure.md)
- [Quantile function of a real measure](../../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/quantile-function/cdf-quantile.md)
- [Oriented interval integral](../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)

## Proof depends on

- [The quantile function as a generalized inverse of the cdf](../../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/quantile-function/cdf-quantile-le-iff.md)
- [The distribution function at the quantile equals the level at continuity points](../../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/cdf-cdf-quantile-eq-of-continuous-at.md)
- [Measurability of the quantile function](../../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/quantile-function/measurable-cdf-quantile.md)
- [Fubini's theorem for iterated integrals](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)

## Expansion

- Separate the inverse estimate for a moving center from the integral identity at a quantile with an atom.

## Sources

- F. Chazal, B. T. Fasy, F. Lecci, B. Michel, A. Rinaldo, and L. Wasserman, [*Robust topological inference: distance to a measure and kernel distance*](https://www.jmlr.org/papers/volume18/15-484/15-484.pdf), *Journal of Machine Learning Research* 18(159) (2018), §2.2, (8) and Lemma 2, p. 7 (not read; unverified), for the distance convention; Lemma 15, (32)–(35), p. 21 (not read; unverified), for the inverse estimate context.
- The main result is derived here.

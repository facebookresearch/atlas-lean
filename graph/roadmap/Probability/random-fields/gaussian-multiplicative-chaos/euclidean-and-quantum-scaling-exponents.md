# Euclidean and quantum scaling exponents of a random set

Fix $\gamma\in[0,2)$, a bounded simply connected planar domain $D$, the [continuum zero-boundary Gaussian free field](../gaussian-free-field/continuum-gaussian-free-field.md) $h$ on $D$ with its [circle averages](circle-average-process-of-the-gff.md) $h_\varepsilon(z)$, and the $\gamma$-Liouville quantum gravity measure

$$
\mu_h(dz)=\lim_{\varepsilon\downarrow0}\varepsilon^{\gamma^2/2}e^{\gamma h_\varepsilon(z)}\,dz,
$$

the limit taken in probability for the weak topology of Radon measures on $D$. It exists and is $\operatorname{CR}(z;D)^{\gamma^2/2}$ times the [Gaussian multiplicative chaos measure](kahane-gaussian-multiplicative-chaos-existence.md) $M_\gamma$ normalized by the variance of $h_\varepsilon(z)$, with $\operatorname{CR}(z;D)$ the conformal radius; for $\gamma=0$ it is Lebesgue measure on $D$. Let $X\subseteq D$ be a random set, defined on the same probability space as $h$, such that the quantities $\operatorname{Leb}(B_\varepsilon(X))$ and $\mu_h(B^\delta(X))$ below are random variables.

- For $\varepsilon>0$ let $B_\varepsilon(X)$ be the set of points of $D$ at Euclidean distance less than $\varepsilon$ from $X$. The set $X$ has **Euclidean scaling exponent** $x\ge0$ if

    $$
    \lim_{\varepsilon\downarrow0}\frac{\log\mathbb E\bigl[\operatorname{Leb}(B_\varepsilon(X))\bigr]}{\log\varepsilon^2}=x.
    $$

- For $z\in D$ and $\delta>0$ let $B^\delta(z)$ be the open Euclidean ball centred at $z$ whose radius is the supremum of the $r>0$ with $\mu_h(B_r(z)\cap D)\le\delta$, the **quantum ball** at scale $\delta$. The ball may extend beyond $D$. If no $r>0$ is admissible, which happens only when $\mu_h(\{z\})\ge\delta$, the radius is $0$ and the ball is empty; if every $r>0$ is admissible, which happens exactly when $\mu_h(D)\le\delta$, the ball is the whole plane. By its mass we mean $\mu_h(B^\delta(z)\cap D)$, which is at most $\delta$. The mass equals $\delta$ when $\delta\le\mu_h(D)<\infty$, $\mu_h(\{z\})=0$ and $\mu_h$ charges no circle centred at $z$. For $\gamma=0$ the radius is $(\delta/\pi)^{1/2}$ whenever $\operatorname{dist}(z,\partial D)>(\delta/\pi)^{1/2}$. Let $B^\delta(X)$ be the set of $z\in D$ with $B^\delta(z)\cap X\ne\emptyset$. The set $X$ has **quantum scaling exponent** $\Delta\ge0$ if

    $$
    \lim_{\delta\downarrow0}\frac{\log\mathbb E\bigl[\mu_h(B^\delta(X))\bigr]}{\log\delta}=\Delta.
    $$

Both definitions require the expectations to be positive for all small $\varepsilon$ and $\delta$; otherwise, for instance for the empty set, $X$ has no exponent in this sense.

## Depends on

- [Continuum zero-boundary Gaussian free field](../gaussian-free-field/continuum-gaussian-free-field.md)
- [Circle averages of the planar GFF](circle-average-process-of-the-gff.md)
- [Kahane's theorem on subcritical Gaussian multiplicative chaos](kahane-gaussian-multiplicative-chaos-existence.md)

## Proof depends on

- [Circle averages of the planar GFF](circle-average-process-of-the-gff.md), for the variance of $h_\varepsilon(z)$
- [Kahane's theorem on subcritical Gaussian multiplicative chaos](kahane-gaussian-multiplicative-chaos-existence.md), for the convergence of the normalized measures
- [Continuity from below for increasing families of sets](../../../MeasureTheory/measures/measures-and-countable-additivity/continuity-of-measures/tendsto-measure-i-union-at-top.md), for the mass of the quantum ball
- [Continuity of measures from below and from above](../../../MeasureTheory/measures/measures-and-countable-additivity/continuity-of-measures/measure-continuity.md), for the empty quantum ball and for the case of mass $\delta$

## Expansion

First compare the two definitions with the cited theorem and its section, in particular the normalization of $\mu_h$, the definition of the quantum ball, its conventions when no radius or every radius is admissible, and whether the exponents are defined through expectations, as here.

## Sources

- B. Duplantier and S. Sheffield, *Liouville quantum gravity and KPZ*, Invent. Math. 185 (2011), 333–393, [Springer](https://doi.org/10.1007/s00222-010-0308-1), Section 1, before Theorem 1.4.

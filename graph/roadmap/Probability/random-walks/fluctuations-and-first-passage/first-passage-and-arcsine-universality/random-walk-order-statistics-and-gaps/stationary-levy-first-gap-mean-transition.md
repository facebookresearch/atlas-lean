# Mean of the stationary first gap across the Lévy index one

The limiting first gap has finite mean above Lévy index one and infinite mean at and below one. In the finite-mean range the expected finite-trajectory gap tends to the limiting mean.

Let $S_0,\dots,S_n$ be the positions of a walk with $S_0=0$ and i.i.d. increments of continuous symmetric density $f$, and let $d_{1,n}$ be the difference of the largest two positions for $n\ge1$. Write $\widehat f(k)=\mathbb E[e^{ikX_1}]$ for the [characteristic function](../../../../characteristic-functions/characteristic-functions-of-finite-measures/characteristic-function/char-fun.md) of the increments. For $0<\mu<2$ and $a>0$, assume the small-frequency expansion $1-\widehat f(k)\sim(a|k|)^\mu$ as $k\to0$ and the matching algebraic density tail

$$
f(x)\sim\frac{a^\mu\Gamma(1+\mu)\sin(\pi\mu/2)}{\pi|x|^{1+\mu}}\qquad(|x|\to\infty).
$$

Here $\Gamma$ denotes Euler's gamma function. Let $D$ denote the [stationary first gap](stationary-first-gap-via-ladder-heights.md). Expectations of the nonnegative variables in the conclusions below are lower Lebesgue integrals, with finite values identified with real numbers.

If $1<\mu<2$, then

$$
\lim_{n\to\infty}\mathbb E[d_{1,n}]=\mathbb E[D]=\tfrac12\mathbb E|X_1|<\infty.
$$

If $0<\mu\le1$, then $\mathbb E[D]=+\infty$ as an extended nonnegative expectation.

The first statement concerns convergence of expectations as well as convergence in law. The second concerns the stationary gap, not an inference from convergence in law about individual finite-trajectory means.

## Expansion

- Prove that, for every $n\ge1$, the topmost gap $d_{1,n}$ and the lowest gap $L_n$, the difference of the two smallest values among $S_0,\dots,S_n$, have the same law (Pitman and Tang, 2023, Corollary 1.4).
- Prove that $D$ has the law of the limit $W_1$ of Pitman and Tang's Corollary 1.4, given by $\mathbb P(W_1>w)=\mathbb P(S_{\tau^+}>w)\,\mathbb P(-S_{\tau_0^-}>w)$ for $w>0$, where $\tau_0^-=\inf\{j\ge1:S_j\le0\}$ (Pitman and Tang, 2023, Corollary 1.4).
- Prove that if $\mathbb E|X_1|<\infty$ and $\mathbb E X_1=0$, then $\lim_{n\to\infty}\mathbb E[L_n]=\mathbb E[D]=\mathbb E[X_1^+]$, where $X_1^+=\max(X_1,0)$ (Pitman and Tang, 2023, Corollary 1.5(ii), Eq. (1.14) for $k=1$).
- Prove that $\mathbb E|X_1|<\infty$ when $1<\mu<2$ (not covered in Pitman and Tang, 2023).
- Prove that $\mathbb E X_1=0$ and $\mathbb E[X_1^+]=\tfrac12\mathbb E|X_1|$ for integrable symmetric increments (not covered in Pitman and Tang, 2023).
- Prove that $\mathbb E[D]=\int_0^\infty\mathbb P(D>\delta)\,d\delta=+\infty$ when $0<\mu\le1$ (stated without proof in Majumdar, Mounaix and Schehr, 2014, §III.B, after Eq. (50)).

The divergent-mean branch uses the large-gap survival tail and the layer-cake formula at power one, not convergence in distribution alone.

## Depends on

- [Order statistics and gaps of a one-dimensional random walk](order-statistics-and-gaps-of-random-walks.md)
- [Characteristic function of a finite measure](../../../../characteristic-functions/characteristic-functions-of-finite-measures/characteristic-function/char-fun.md)
- [Stationary first gap of a continuous symmetric walk via ladder heights](stationary-first-gap-via-ladder-heights.md)
- [Lower Lebesgue integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral.md)
- [Real power of a real number](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow.md)
- [Independence of σ-fields, random variables and events](../../../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md)

## Proof depends on

- [Power-law tail of the stationary first gap of a Lévy flight](stationary-levy-first-gap-power-tail.md)
- [Layer-cake formula for powers](../../../../../MeasureTheory/integration/layer-cake-formula/lintegral-rpow-eq-lintegral-meas-le-mul.md)

## Sources

- J. Pitman and W. Tang, *Extreme order statistics of random walks*, Ann. Inst. H. Poincaré Probab. Statist. 59 (2023), 97–116, [arXiv:2007.13991v2](https://arxiv.org/abs/2007.13991v2), Proposition 1.2(i) and Corollary 1.5(ii), Eq. (1.14) for $k=1$ and mean-zero increments, pp. 3–4 of the authors' version. Their common law of the bottom and top gaps is the one in Corollary 1.4.
- S. N. Majumdar, P. Mounaix, and G. Schehr, *On the gap and time interval between the first two maxima of long random walks*, J. Stat. Mech. (2014), no. 9, [arXiv:1405.1222v2](https://arxiv.org/abs/1405.1222v2), §I, Eqs. (1)–(2), p. 4 of the authors' version, for the model, §III.B, Eq. (46), p. 16, for the matching density tail, and the text after Eq. (50), p. 17, for the stationary mean transition, including $\mu=1$.
- C. Godrèche and J.-M. Luck, *New insights into the distribution of the topmost gap in random walks and Lévy flights*, J. Stat. Mech. (2025), 073207, [arXiv:2502.18391v2](https://arxiv.org/abs/2502.18391v2), §3, discussion after Eq. (39), p. 8, for the finite stationary first moment when $\theta>1$.
- F. W. J. Olver et al. (eds.), *NIST Digital Library of Mathematical Functions*, version 1.2.8, [§5.2(i), Eq. (5.2.1)](https://dlmf.nist.gov/5.2.E1), for Euler's gamma function on positive arguments.

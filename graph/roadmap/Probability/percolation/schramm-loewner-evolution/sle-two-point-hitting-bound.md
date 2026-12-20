# Two-point hitting bound for chordal SLE

Fix $0<\kappa<8$, and write $s=1-\kappa/8$ and $\Gamma$ for the full chordal $\mathrm{SLE}_\kappa$ trace from $0$ to $\infty$ in $\mathbb H$. Fix a closed square $K\subset\mathbb H$ of positive side length with diameter less than one tenth of its distance to $\mathbb R$. There exist $C<\infty$ and $\varepsilon_0>0$ such that for distinct $z,w\in K$ and $0<\varepsilon<\varepsilon_0$,

$$\mathbb P\big(\Gamma\cap B(z,\varepsilon)\ne\emptyset,\ \Gamma\cap B(w,\varepsilon)\ne\emptyset\big)\le C\,\varepsilon^{2s}|z-w|^{-s}.$$

This is an equal-radius upper bound away from the real boundary; it asserts neither a matching lower bound nor the existence of a two-point Green-function limit.

## Depends on

- [Existence of the chordal SLE trace](rohde-schramm-existence-of-sle-trace.md)

## Proof depends on

- [One-point hitting estimate for chordal SLE](sle-one-point-hitting-estimate.md)
- [Strong Markov property of Brownian motion](../../stochastic-calculus/strong-markov-property-and-reflection-principle/strong-markov.md)

## Proof sketch

Beffara's §3 first treats pairs at separation small compared with their heights, with disjoint disks. At scale $\delta=|z-w|/2$, the trace must get to the separator near the pair, at cost at most a constant times $\delta^s$. Use the domain Markov property at the successive separator-crossing stopping times. Bounds on harmonic measure control each return toward one disk while the path is already close to the other. Summing the contributions of those return histories bounds the remaining conditional joint probability by a constant times $(\varepsilon/\delta)^{2s}$; multiplying yields the displayed power of $|z-w|$. Conditioning once on the first disk is not sufficient: the other disk need not still be at distance of order $\delta$ from the hull. When $4<\kappa<8$, a disk swallowed without being visited cannot contribute a later first visit. For $|z-w|\le2\varepsilon$ the one-point bound alone is enough, since $\varepsilon^s\le 2^s\varepsilon^{2s}|z-w|^{-s}$.

## Sources

- V. Beffara, [*The dimension of the SLE curves*](https://doi.org/10.1214/07-AOP364), Ann. Probab. 36 (2008), 1421–1452, §3 (separator construction, successive scale bounds, and the final inequality for $P(E_\varepsilon(z,z'))$); [arXiv:math/0211322v3](https://arxiv.org/abs/math/0211322v3).

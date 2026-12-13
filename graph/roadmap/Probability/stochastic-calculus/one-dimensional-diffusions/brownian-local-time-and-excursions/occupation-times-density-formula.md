# Occupation-times density formula for Brownian motion

For every nonnegative Borel function $g : \mathbb{R} \to [0, \infty]$ and every $t \ge 0$, Brownian local time is almost surely the Lebesgue density of the occupation measure: $\int_0^t g(B_s)\,ds = \int_{\mathbb{R}} g(a) L_t^a\,da$.

Let $(B_t)_{t \ge 0}$ be a standard real Brownian motion with jointly continuous local time $(L_t^a)_{t \ge 0, a \in \mathbb{R}}$ under the Tanaka normalization. Then almost surely, for every $t \ge 0$ and every nonnegative Borel function $g : \mathbb{R} \to [0, \infty]$ (or bounded Borel $g$),

$$
\int_0^t g(B_s)\, ds = \int_{\mathbb{R}} g(a)\, L_t^a\, da.
$$

Equivalently, for every $a \in \mathbb{R}$ and $t \ge 0$, almost surely

$$
L_t^a = \lim_{\varepsilon \downarrow 0} \frac{1}{2\varepsilon} \int_0^t \mathbf{1}_{\{|B_s - a| < \varepsilon\}}\, ds.
$$

This identifies $a \mapsto L_t^a$ as the Radon–Nikodym density of the occupation measure $A \mapsto \int_0^t \mathbf{1}_A(B_s)\, ds$ with respect to Lebesgue measure on $\mathbb{R}$.

## Depends on

- [Tanaka's formula for Brownian motion at a fixed level](../../it-s-formula/tanaka-formula-for-brownian-motion-at-a-fixed-le.md)
- [Quadratic variation of continuous local martingales](../../../martingales/quadratic-variation-of-continuous-local-martingales/quadratic-variation-process-m-for-continuous-loc.md)
- [Trotter's theorem on joint continuity of Brownian local time](trotter-jointly-continuous-brownian-local-time.md)

## Proof depends on

- [Tanaka's formula for Brownian motion at a fixed level](../../it-s-formula/tanaka-formula-for-brownian-motion-at-a-fixed-le.md)
- [Itô's formula for Itô processes with locally integrable coefficients](../../it-s-formula/ito-formula-for-ito-processes-time-dependent-loc.md)
- [Trotter's theorem on joint continuity of Brownian local time](trotter-jointly-continuous-brownian-local-time.md)

## Sources

- D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*, 3rd ed., Grundlehren der mathematischen Wissenschaften 293, Springer (1999), [Springer](https://link.springer.com/book/10.1007/978-3-662-06400-9), Chapter VI, Section 1, Corollary 1.6 (p. 224).
- I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, 2nd ed., Graduate Texts in Mathematics 113, Springer (1991), [Springer](https://link.springer.com/book/10.1007/978-1-4612-0949-2), Chapter 3, Section 3.7, Corollary 3.7.1 (with local time scaled by $1/2$ relative to Tanaka's normalization here).

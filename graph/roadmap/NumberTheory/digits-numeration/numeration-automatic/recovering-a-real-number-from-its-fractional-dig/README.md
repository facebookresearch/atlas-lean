# Recovering a real number from its fractional digits

Let $b\ge2$ be a natural base and let $0\le x<1$ be real. For $i\ge0$, take $d_i$ to be the remainder modulo $b$ of $\lfloor b^{i+1}x\rfloor$. Then

$$\sum_{i=0}^\infty \frac{d_i}{b^{i+1}}=x.$$

## Idea

Each extra digit chooses one of the equal subintervals of the preceding interval. The left endpoint after $m$ choices is a truncation of the sum; the entire interval has length $b^{-m}$.

## Statements

- [Reconstruction on the half-open unit interval](reconstruction-on-the-half-open-unit-interval.md) — `Real.ofDigits_digits`.

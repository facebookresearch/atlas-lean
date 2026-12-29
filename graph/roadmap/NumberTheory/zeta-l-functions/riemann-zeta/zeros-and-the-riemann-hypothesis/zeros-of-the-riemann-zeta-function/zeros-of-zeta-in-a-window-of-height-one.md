# Number of zeros of the Riemann zeta function in a window of height one

For real $a<b$ let $N(a,b)$ be the number of zeros $\rho$ of the Riemann zeta function with $0<\operatorname{Re}\rho<1$ and $a<\operatorname{Im}\rho\le b$, counted with multiplicity. Then for every real $t$

$$
N(t,t+1)\le225\,\log(|t|+4).
$$

No assumption is made on zeros with the ordinates $t$ and $t+1$.

## Depends on

- [Zeros in a window](window-zeros.md)
- [The open critical strip](open-critical-strip.md)
- [Count with multiplicity](count-with-multiplicity.md)

## Proof depends on

- [Jensen's formula](../../../../../Analysis/complex-analysis/entire-functions/value-distribution-and-zeros/jensen-formula.md)
- [Functional equation of the Riemann xi function](../../riemann-xi-function/riemann-xi-one-sub.md)
- [The xi function in terms of the completed zeta function](../../riemann-xi-function/riemann-xi-eq-mul-completed-riemann-zeta.md)

## Expansion

First compare the statement with the cited chapter (not read; unverified). The proof uses two facts that have no page of their own: $\zeta(s)=\frac s{s-1}-sI(s)$ with $|I(s)|\le1/\operatorname{Re}s$ for $\operatorname{Re}s>0$, and the bound $|\zeta(s)-1|\le\frac{\pi^2}6-1$ on $\operatorname{Re}s=2$. A good expansion separates the bound for $(s-1)\zeta(s)$ in the half-plane $\operatorname{Re}s\ge\frac18$ from the count of zeros in a disc.

## Sources

- Compare H. Davenport, *Multiplicative Number Theory*, 3rd ed., revised by H. L. Montgomery, Graduate Texts in Mathematics 74, Springer, 2000, Chapter 15 (not read; unverified).
- The form given here and its proof are derived here.

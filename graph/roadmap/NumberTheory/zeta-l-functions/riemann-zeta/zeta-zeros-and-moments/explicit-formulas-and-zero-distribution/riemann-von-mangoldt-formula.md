# Riemann–von Mangoldt formula for $N(T)$

The number $N(T)$ of nontrivial zeros of $\zeta(s)$ with imaginary part in $(0, T]$ satisfies $N(T) = \frac{T}{2\pi}\log\frac{T}{2\pi e} + \frac{7}{8} + S(T) + O(1/T)$ for every $T \ge 2$ that is not the ordinate of a zero, with $S(T) = O(\log T)$ for all $T \ge 2$.

Let $N(T)$ denote the number of zeros $\rho = \beta + i\gamma$ of the Riemann zeta function with $0 < \beta < 1$ and $0 < \gamma \le T$, counted with multiplicity, and let $S(T)$ be the argument function of $\zeta(\tfrac{1}{2} + iT)$. Then for every real $T \ge 2$ that is not the ordinate of a zero of $\zeta(s)$,

$$
N(T) = \frac{T}{2\pi} \log \frac{T}{2\pi e} + \frac{7}{8} + S(T) + O\!\left(\frac{1}{T}\right),
$$

with an absolute implied constant. Moreover, Backlund's estimate holds uniformly for all $T \ge 2$:

$$
S(T) = O(\log T),
$$

and consequently, for every real $T \ge 2$ (including zero ordinates),

$$
N(T) = \frac{T}{2\pi} \log \frac{T}{2\pi e} + O(\log T).
$$

In particular, the local zero count in any unit interval satisfies $N(T + 1) - N(T) = O(\log T)$ for all $T \ge 2$.

## Depends on

- [Zero-counting function of the Riemann zeta function](../../zeros-and-the-riemann-hypothesis/zeros-of-the-riemann-zeta-function/zeta-zero-count.md)
- [Argument function $S(T)$ of the Riemann zeta function](argument-function-s-of-t.md)

## Proof depends on

- [Zero-counting function of the Riemann zeta function](../../zeros-and-the-riemann-hypothesis/zeros-of-the-riemann-zeta-function/zeta-zero-count.md)
- [Argument function $S(T)$ of the Riemann zeta function](argument-function-s-of-t.md)
- [Functional equation of the Riemann xi function](../../riemann-xi-function/riemann-xi-one-sub.md)
- [Basic properties of the Riemann xi function](../../riemann-xi-function/riemann-xi-entire-functional-equation-an.md)
- [Argument principle for a piecewise smooth Jordan contour](../../../../../Analysis/complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/argument-principle/argument-principle-on-a-piecewise-smooth-jordan-contour.md)

## Expansion

Break the proof into: (1) applying the argument principle to $\xi(s)$ on the rectangle with vertices $2 - iT$, $2 + iT$, $-1 + iT$, $-1 - iT$ using the functional equation $\xi(1 - s) = \xi(s)$ and conjugate symmetry to reduce $2\pi N(T)$ to $\Delta \arg \xi(s)$ along the quarter-contour from $2$ to $2 + iT$ to $\tfrac{1}{2} + iT$; (2) evaluating $\arg(\tfrac{1}{2} s(s - 1) \pi^{-s/2} \Gamma(s/2))$ by Stirling's asymptotic formula for $\log \Gamma(\tfrac{1}{4} + iT/2)$ to obtain the main term $\frac{T}{2\pi}\log\frac{T}{2\pi e} + \frac{7}{8} + O(1/T)$; and (3) proving Backlund's bound $S(T) = O(\log T)$ via Jensen's formula applied to $g(z) = \tfrac{1}{2}(\zeta(z + iT) + \zeta(z - iT))$ on a disc centered at $z = 2$ (around $2 + iT$ for $\zeta$).

## Sources

- H. von Mangoldt, *Zur Verteilung der Nullstellen der Riemannschen Funktion $\xi(t)$*, [Math. Ann. 60 (1905), 1–19](https://doi.org/10.1007/BF01447494).
- R. J. Backlund, *Über die Nullstellen der Riemannschen Zetafunktion*, [Acta Math. 41 (1918), 345–375](https://doi.org/10.1007/BF02422950).
- E. C. Titchmarsh (revised by D. R. Heath-Brown), [*The Theory of the Riemann Zeta-Function*](https://global.oup.com/academic/product/the-theory-of-the-riemann-zeta-function-9780198533696), 2nd ed., Oxford University Press (1986), Theorems 9.3 and 9.4, pp. 212–214.
- H. L. Montgomery and R. C. Vaughan, [*Multiplicative Number Theory I: Classical Theory*](https://doi.org/10.1017/CBO9780511618314), Cambridge University Press (2007), Theorem 14.1, Corollary 14.2, and Corollary 14.3, pp. 452–454.

# Change of the argument of the Riemann zeta function on a horizontal segment

Let $T\ge2$ be a real number such that $\zeta(\sigma+iT)\ne0$ for $\frac12\le\sigma\le2$. Let $\alpha(T)$ be the change of a continuous argument of $\zeta(s)$ when $s$ runs along straight segments from $2$ to $2+iT$ and then to $\frac12+iT$. Then

$$
|\alpha(T)|\le38\,\log(T+6).
$$

On the first segment $\operatorname{Re}\zeta(s)>\frac13$, so the argument changes there by less than $\frac\pi2$.

## Depends on

- [Argument of a complex number](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/the-principal-logarithm-of-a-product/argument-of-a-complex-number.md)

## Proof depends on

- [Jensen's formula](../../../../../Analysis/complex-analysis/entire-functions/value-distribution-and-zeros/jensen-formula.md)

## Expansion

First compare the proof with the cited chapter and with R. J. Backlund, *Über die Nullstellen der Riemannschen Zetafunktion*, Acta Mathematica 41 (1916), 345–375 (not read; unverified). The proof uses three facts that have no page of their own: $\zeta(s)=\frac s{s-1}-sI(s)$ with $|I(s)|\le1/\operatorname{Re}s$ for $\operatorname{Re}s>0$, the bound $|\zeta(s)-1|\le\frac{\pi^2}6-1$ on $\operatorname{Re}s=2$, and $\zeta(\bar s)=\overline{\zeta(s)}$. A good expansion bounds the number of zeros of $\operatorname{Re}\zeta(\sigma+iT)$ for $\frac12\le\sigma\le2$ by the number of zeros in a disc of the function $\frac12\bigl(\zeta(z+2+iT)+\zeta(z+2-iT)\bigr)$.

## Related topics

- [Horizontal argument change and real zeros of an auxiliary function](../../../dirichlet-l-functions/zeros-and-the-generalized-riemann-hypothesis/zeros-of-dirichlet-l-functions/primitive-dirichlet-horizontal-argument.md), for Dirichlet L-functions

## Sources

- Compare H. Davenport, *Multiplicative Number Theory*, 3rd ed., revised by H. L. Montgomery, Graduate Texts in Mathematics 74, Springer, 2000, Chapter 15 (not read; unverified).
- The form given here and its proof are derived here.

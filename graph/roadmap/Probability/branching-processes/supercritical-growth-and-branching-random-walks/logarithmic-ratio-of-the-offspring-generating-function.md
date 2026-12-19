# Logarithmic ratio of the offspring generating function near 1

Let $\nu$ be a probability law on $\mathbb N$ with
[generating function](../../characteristic-functions/probability-generating-functions/pgf.md)
$f(s)=\sum_{k\ge0}\nu(\{k\})\,s^k$ and [mean offspring number](../galton-watson-process/mean.md)
$m=\sum_{k\ge0}k\,\nu(\{k\})$, and suppose that $1<m<\infty$. For $0<s<1$
both $\log s$ and $\log f(s)$ are negative real numbers: some $k\ge1$ has
$\nu(\{k\})>0$, so $0<\nu(\{k\})s^k\le f(s)<1$. Then

$$\lim_{s\uparrow1}\frac{\log f(s)}{\log s}=m .$$

## Depends on

- [Probability generating function](../../characteristic-functions/probability-generating-functions/pgf.md)
- [Mean offspring number](../galton-watson-process/mean.md)

## Proof depends on

- [The generating function is differentiable on `(-1, 1)`](../galton-watson-process/has-deriv-at-pgf.md)

## Sources

- R. Lyons and Y. Peres, *Probability on Trees and Networks*, corrected edition of August 19, 2026, <https://rdlyons.pages.iu.edu/prbtree/book.pdf>, Section 5.1: the limit, by l'Hôpital's rule, in the proof of the Seneta–Heyde theorem (p. 138); equation (5.3), $f'(1)=m$ (p. 135); Exercise 5.1, $\lim_{s\uparrow1}f'(s)=m$ (p. 136).

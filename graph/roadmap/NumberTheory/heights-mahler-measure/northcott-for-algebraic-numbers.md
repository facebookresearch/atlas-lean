# Northcott's theorem for algebraic numbers of bounded degree

For an algebraic number $\alpha$ let $h(\alpha)$ be its absolute logarithmic Weil height, the
[height of the pair](root-height-bound/abs-log-height-pair-eq-abs-log-height.md) $(\alpha, 1)$. For
every number field $K$ that contains $\alpha$ it is

$$h(\alpha) = \frac{1}{[K : \mathbb{Q}]} \Biggl( \sum_{\mathfrak{p}} \log \max(1, \|\alpha\|_{\mathfrak{p}})
  + \sum_{\sigma : K \to \mathbb{C}} \log \max(1, |\sigma(\alpha)|) \Biggr),$$

where $\mathfrak{p}$, $\|\cdot\|_{\mathfrak{p}}$ and $\sigma$ are as in the definition of the
[$\ell^2$-height](l2-height-of-projective-points.md).

Let $D \ge 1$ be an integer and $B$ a real number. Then the set of the algebraic numbers $\alpha \in
\overline{\mathbb{Q}}$ with

$$[\mathbb{Q}(\alpha) : \mathbb{Q}] \le D \qquad \text{and} \qquad h(\alpha) \le B$$

is finite.

## Depends on

- [Absolute logarithmic height of a tuple](root-height-bound/abs-log-height.md)
- [Pair height and the canonical height](root-height-bound/abs-log-height-pair-eq-abs-log-height.md)
- [ℓ²-height of a point of projective space](l2-height-of-projective-points.md), for the notation

## Proof depends on

- [Absolute logarithmic height from the algebraic Mahler measure](absolute-height-and-mahler-measure/abs-log-height-eq-log-algebraic-mahler-m.md)
- [The degree of a simple algebraic extension is the degree of the minimal polynomial](../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/degree-of-simple-algebraic-extension.md),
  for $[\mathbb{Q}(\alpha) : \mathbb{Q}]$ as the degree of the minimal polynomial of $\alpha$ over $\mathbb{Q}$
- [Algebraic Mahler measure](absolute-height-and-mahler-measure/algebraic-mahler-measure.md)
- [Positive primitive integral minimal polynomial](absolute-height-and-mahler-measure/positive-primitive-int-minpoly.md),
  which is [not zero](absolute-height-and-mahler-measure/positive-primitive-int-minpoly-ne-zero.md)
- [The positive primitive integral minimal polynomial has the degree of the minimal polynomial](absolute-height-and-mahler-measure/positive-primitive-int-minpoly-nat-degre-2.md)
- [An algebraic element is a root of its positive primitive integral minimal polynomial](absolute-height-and-mahler-measure/positive-primitive-int-minpoly-eval-at.md)
- [Finitely many integer polynomials of bounded degree and Mahler measure](absolute-height-and-mahler-measure/finitely-many-polynomials-of-bounded-mahler-measure.md)
- [A polynomial over an integral domain has at most as many roots as its degree](../../Algebra/zeros-of-polynomials/card-roots-le-degree.md)

## Expansion

Compare the statement, and its normalization of the height, with the theorem cited below. All the
results that the proof uses are in Lean.

## Sources

- E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, New Mathematical Monographs 4,
  Cambridge University Press, 2006, Theorem 1.6.8, for Northcott's theorem. The proof by the Mahler
  measure of the minimal polynomials is derived here.

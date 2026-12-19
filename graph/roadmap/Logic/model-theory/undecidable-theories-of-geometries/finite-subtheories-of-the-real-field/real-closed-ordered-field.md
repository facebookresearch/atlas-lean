# Real closed ordered field

Let $\mathcal{L}_{\mathrm{or}} = \{+, -, \times, 0, 1, \le\}$ be the first-order language of ordered rings. The first-order $\mathcal{L}_{\mathrm{or}}$-theory $\mathrm{RCF}$ (written $\mathrm{RCOF}$ in van den Dries and Henson) consists of:

1. the axioms for [ordered fields](../../../../SetTheory/number-systems/order-completeness-of-the-real-line/ordered-field.md);
2. the sentence $\forall y\,(y \ge 0 \to \exists x\,(y = x^2))$, asserting that every nonnegative element has a square root;
3. for every odd integer $n \ge 1$, the sentence

    $$
    \forall y_1 \dots \forall y_n\,\exists x\,(x^n + y_1 x^{n-1} + \dots + y_{n-1} x + y_n = 0),
    $$

    asserting that every monic polynomial of odd degree has a root.

A *real closed ordered field* is an $\mathcal{L}_{\mathrm{or}}$-structure satisfying $\mathrm{RCF}$. A real closed field admits a unique ordering compatible with its [field](../../../../Algebra/rings-and-fields/field.md) structure, whose nonnegative elements are the squares.

## Depends on

- [Field](../../../../Algebra/rings-and-fields/field.md)
- [An ordered field](../../../../SetTheory/number-systems/order-completeness-of-the-real-line/ordered-field.md)

## Proof depends on

None.

## Sources

- D. Marker, "Introduction to Model Theory", in *Model Theory, Algebra, and Geometry* (eds. D. Haskell, A. Pillay and C. Steinhorn), MSRI Publications Vol. 39, Cambridge University Press, 2000, pp. 15-35, <https://library.slmath.org/books/Book39/files/marker.pdf>: §3, p. 24 (axioms (i)-(iii) for $\mathrm{RCF}$ in $\mathcal{L}_{\mathrm{or}}$).
- L. van den Dries and C. W. Henson, *Lecture Notes for Mathematics 571, Fall 2016: Model Theory*, University of Illinois at Urbana-Champaign, 2016, <https://www.math.mcgill.ca/atserunyan/Courses/2016F.Math571.MT/Henson--van%20den%20Dries.pdf>: §12, p. 73 (axioms (1) and $(2_n)$ for $\mathrm{RCOF}$ and uniqueness of the compatible ordering).
- M. Schweighofer, *Real Algebraic Geometry, Positivity and Convexity*, lecture notes (version of 10 May 2022), arXiv:2205.04211v1, <https://arxiv.org/pdf/2205.04211v1>: §1.4, Definitions 1.4.4 and 1.4.9 and Remark 1.4.5, pp. 13-14.

# The affine kernel of a beam with two free ends

Let $L>0$ and impose free conditions at both ends of the [spatial beam problem](spatial-modes-with-like-beam-ends.md). The zero eigenspace, including the zero function, is

$$
\{X\in C^4([0,L];\mathbb R): X^{(4)}=0\text{ on }(0,L),\quad X''=X^{(3)}=0\text{ at }0,L\}
=\{x\mapsto A+Bx : A,B\in\mathbb R\}.
$$

Here functions are compared on $[0,L]$ and endpoint derivatives are one-sided. The constant function $1$ and the identity $x\mapsto x$ form a basis over $\mathbb R$. Thus zero has geometric multiplicity two.

## Depends on

- [Spatial modes with like beam ends](spatial-modes-with-like-beam-ends.md)
- [Basis of a vector space](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/vector-space-basis.md)

## Proof depends on

- [Gluing smooth functions on adjacent intervals](../../../../Analysis/real-functions/differential-calculus/smooth-functions-and-higher-derivatives/cont-diff-on-piecewise-icc.md), for extending a function by its endpoint tangents before applying the constancy criterion.
- [Zero derivative on an interval gives a constant](../../../../Analysis/real-functions/differential-calculus/smooth-functions-and-higher-derivatives/functions-with-zero-fourth-derivative-on-an-inte/eq-of-deriv-eq-zero-on-ioo.md), applied successively to the third derivative and the lower derivatives after subtracting polynomial terms.
- [Differentiating polynomial functions](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/differentiation-of-polynomial-functions/evaluating-the-formal-derivative.md)

## Expansion

Separate the reduction to a cubic with one-sided endpoint traces from the free boundary equations. Check the converse for every affine function and independence on a positive-length interval.

## Sources

The result is derived here using the conventions of the linked spatial problem. The following references are for comparison only.

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=149), Toronto APM346, 7 June 2021 snapshot, §4.2.2, Example 4.2.8, p. 139 after (4.2.47) (not read; unverified).
- L. Mercredi Chasman and Jooyeon Chung, [*Spectrum of the free rod under tension and compression*](https://arxiv.org/pdf/1704.04494v1), arXiv:1704.04494v1, p. 1 (1)–(3), p. 8 Lemma 3(1) and p. 10 Case 4, with zero tension on $(-1,1)$. *Applicable Analysis* **98** (2019), 2145–2177 (not read; unverified).
- Luigi Provenzano, [*Inequalities between Dirichlet and Neumann eigenvalues of the polyharmonic operators*](https://arxiv.org/pdf/1910.06622v1), arXiv:1910.06622v1, p. 3, Remark 1.2, Neumann conditions with $m=2$ on $(0,1)$. *Proc. Amer. Math. Soc.* **147** (2019), 4813–4821 (not read; unverified).

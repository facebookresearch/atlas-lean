# The affine kernel of a beam with two free ends

For a beam of length $L>0$, let $E_0$ be the real solution space of the [spatial beam problem](spatial-modes-with-like-beam-ends.md) at parameter zero with two free ends. It consists of the real $C^4$ functions $X$ on $[0,L]$ satisfying

$$
X^{(4)}(x)=0\quad(0<x<L),\qquad
X''(0)=X^{(3)}(0)=X''(L)=X^{(3)}(L)=0.
$$

Endpoint derivatives are taken from inside the interval. Functions are compared only on $[0,L]$.

A real function $X$ on this interval belongs to $E_0$ if and only if there are real numbers $A,B$ such that

$$
X(x)=A+Bx\qquad(0\le x\le L).
$$

The zero function belongs to $E_0$. A spatial mode must be nonzero somewhere on the interval.

## Depends on

- [Spatial modes with like beam ends](spatial-modes-with-like-beam-ends.md)

## Proof depends on

- [Cubic beam profiles and endpoint derivatives at zero parameter](cubic-profiles-at-zero-with-endpoint-traces.md)
- [Evaluating the formal derivative](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/differentiation-of-polynomial-functions/evaluating-the-formal-derivative.md)

## Expansion

Check which coefficients of the cubic the four free boundary equations constrain. For the converse, verify the interior equation and both pairs of one-sided traces for every affine function, including $A=B=0$.

## Related topics

- [A basis for the zero eigenspace of a beam with two free ends](basis-of-the-free-beam-zero-eigenspace.md)

## Sources

The result is derived here using the conventions of the linked spatial problem. The following references are for comparison only.

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=149), Toronto APM346, 7 June 2021 snapshot, §4.2.2, Example 4.2.8, p. 139 after (4.2.47) (not read; unverified).
- L. Mercredi Chasman and Jooyeon Chung, [*Spectrum of the free rod under tension and compression*](https://arxiv.org/pdf/1704.04494v1), arXiv:1704.04494v1, p. 1 (1)–(3), p. 8 Lemma 3(1) and p. 10 Case 4, with zero tension on $(-1,1)$. *Applicable Analysis* **98** (2019), 2145–2177 (not read; unverified).
- Luigi Provenzano, [*Inequalities between Dirichlet and Neumann eigenvalues of the polyharmonic operators*](https://arxiv.org/pdf/1910.06622v1), arXiv:1910.06622v1, p. 3, Remark 1.2, Neumann conditions with $m=2$ on $(0,1)$. *Proc. Amer. Math. Soc.* **147** (2019), 4813–4821 (not read; unverified).

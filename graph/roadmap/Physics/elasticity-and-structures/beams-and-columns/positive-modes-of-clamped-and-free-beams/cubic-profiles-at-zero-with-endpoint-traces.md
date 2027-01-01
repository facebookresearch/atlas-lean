# Cubic beam profiles and endpoint derivatives at zero parameter

Let $L>0$ and let $X$ be a real $C^4$ function on $[0,L]$ satisfying $X^{(4)}(x)=0$ for $0<x<L$. Derivatives at $0$ are taken from the right and those at $L$ from the left. No end conditions are imposed.

Write $A=X(0)$, $B=X'(0)$, $C=X''(0)$, and $D=X^{(3)}(0)$. Then for every $x\in[0,L]$,

$$
\begin{aligned}
X(x)&=A+Bx+\tfrac12 Cx^2+\tfrac16 Dx^3,\\
X'(x)&=B+Cx+\tfrac12 Dx^2,\\
X''(x)&=C+Dx,\\
X^{(3)}(x)&=D.
\end{aligned}
$$

The polynomial has degree at most three. All identities hold on the closed interval with no regularity assumption outside it.

## Depends on

- [Spatial modes with like beam ends](spatial-modes-with-like-beam-ends.md)
- [Continuous differentiability on a set](../../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)

## Proof depends on

- [Gluing $C^n$ functions on adjacent closed intervals](../../../../Analysis/real-functions/differential-calculus/smooth-functions-and-higher-derivatives/cont-diff-on-piecewise-icc.md)
- [Zero derivative on an interval gives a constant](../../../../Analysis/real-functions/differential-calculus/smooth-functions-and-higher-derivatives/functions-with-zero-fourth-derivative-on-an-inte/eq-of-deriv-eq-zero-on-ioo.md)
- [Evaluating the formal derivative](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/differentiation-of-polynomial-functions/evaluating-the-formal-derivative.md)

## Expansion

Verify the constancy argument successively for the third derivative and the lower derivatives after subtracting the polynomial terms. Check that each function to which the constancy criterion is applied can be extended by its endpoint tangents, with the one-sided derivatives preserved at both joins.

## Sources

This result is derived here using the conventions of the [spatial beam problem](spatial-modes-with-like-beam-ends.md). The [references for the affine kernel](free-end-conditions-at-zero-spatial-eigenvalue.md#sources) are for comparison only.

# A positive-parameter beam profile from its four left traces

Let $L>0$ be the length of a beam and $k>0$ a real parameter. For any real numbers $a,b,c,d$, there is a unique $X\in C^4([0,L];\mathbb R)$ satisfying

$$
X^{(4)}(x)=k^4 X(x)\quad(0<x<L),\qquad
(X(0),X'(0),X''(0),X^{(3)}(0))=(a,b,c,d).
$$

Use one-sided derivatives at the endpoints. No condition is imposed at $L$. The general solution, parametrized by these four initial values, is given for $0\le x\le L$ by

$$
\begin{aligned}
X(x)={}&\frac{a}{2}\bigl(\cosh(kx)+\cos(kx)\bigr)
 +\frac{b}{2k}\bigl(\sinh(kx)+\sin(kx)\bigr)\\
 &+\frac{c}{2k^2}\bigl(\cosh(kx)-\cos(kx)\bigr)
 +\frac{d}{2k^3}\bigl(\sinh(kx)-\sin(kx)\bigr).
\end{aligned}
$$

## Depends on

- [Continuous differentiability on a set](../../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Derivative at a point](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [The four-term mode family](../beam-modes-simply-supported-mode-and-clamped-fre/mode-family.md)

## Proof depends on

- [Fourth derivative of the mode family](../beam-modes-simply-supported-mode-and-clamped-fre/mode-family-iterated-deriv-four.md)
- [Boundary traces of the mode family](../beam-modes-simply-supported-mode-and-clamped-fre/mode-family-traces.md), with the evaluation point set to zero.
- [Variation of constants on a compact interval](../../../../Analysis/ordinary-differential-equations/variation-of-constants-on-a-compact-interval.md), for uniqueness with zero forcing and state $(X,X',X'',X^{(3)})$.
- [Chain rule for derivatives](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md)

## Related topics

- [Clamped left end](left-clamped-beam-profile.md)
- [Free left end](left-free-beam-profile.md)

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=148), University of Toronto APM346, 7 June 2021 snapshot (PDF copyright 2026), §4.2.2, Example 4.2.8, (4.2.39) and (4.2.44), p. 138, for the differential equation and its four-term family. The text displays the family without proving that it spans.
- Tianxiang Zheng and Lixin Xu, [*Mechanical Response of MEMS Suspended Inductors under Shock Using the Transfer Matrix Method*](https://doi.org/10.3390/mi14061187), *Micromachines* **14** (2023), 1187, §2.2, pp. 4–5, (2)–(4), coefficient recovery before (7) and the first row of (8) with the functions below it. Their $\beta$ is $k$; their initial moment and shear are the second and third derivatives multiplied by the bending stiffness.

# Positive-parameter profiles with a free left end

Let $L,k>0$. Consider the real functions $X\in C^4([0,L])$ satisfying $X^{(4)}=k^4X$ on $(0,L)$ and $X''(0)=X^{(3)}(0)=0$, with derivatives at zero taken from the right. There is no condition at $L$.

These are exactly the profiles

$$
X(x)=A\bigl(\cosh(kx)+\cos(kx)\bigr)+B\bigl(\sinh(kx)+\sin(kx)\bigr),\qquad 0\le x\le L.
$$

Each profile has a unique pair of real coefficients $A,B$. All pairs are allowed, including $(0,0)$ for the zero solution.

## Depends on

- [Continuous differentiability on a set](../../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Derivative at a point](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [The four-term mode family](../beam-modes-simply-supported-mode-and-clamped-fre/mode-family.md)
- [Spatial modes with like beam ends](spatial-modes-with-like-beam-ends.md), for the local end conditions only.

## Proof depends on

- [The profile from its four left traces](beam-profile-from-four-left-traces.md)
- [Boundary traces of the mode family](../beam-modes-simply-supported-mode-and-clamped-fre/mode-family-traces.md), with the evaluation point set to zero.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=148), University of Toronto APM346, 7 June 2021 snapshot (PDF copyright 2026), §4.2.2, Example 4.2.8, (4.2.39) and (4.2.44), p. 138, and the free-end family after (4.2.47), p. 139. The latter display concerns two free ends.
- Tianxiang Zheng and Lixin Xu, [*Mechanical Response of MEMS Suspended Inductors under Shock Using the Transfer Matrix Method*](https://doi.org/10.3390/mi14061187), *Micromachines* **14** (2023), 1187, §2.2, pp. 4–5, (2)–(4), coefficient recovery before (7) and the first row of (8) with the functions below it. Use the transfer of displacement with zero moment and shear at the input.

# Sonic change of type for stationary sound

Consider Ivrii’s stationary acoustic model $((v\cdot\nabla)^2-c^2\Delta)u=0$ in $n\ge2$ spatial dimensions, with a smooth velocity field $v=v(x)$ and sound speed $c>0$. At a fixed point, use the sign convention for the principal quadratic form

$$Q(\xi)=c^2|\xi|^2-(v\cdot\xi)^2.$$

The equation is elliptic where $|v|<c$. Where $|v|>c$, the principal form has one negative direction and $n-1$ positive directions, so the stationary equation is hyperbolic. At a sonic point $|v|=c$ there is one null direction, along the flow. Thus regions on opposite sides of a change of sign of $|v|-c$ have different types, separated by a degeneracy of the principal part.

## Depends on

- [Speed of sound in an ideal gas](speed-of-sound-in-an-ideal-gas.md): the sound speed is compared with the magnitude of the flow velocity; no particular ideal-gas formula for that speed is required here.
- [Directional derivative from the gradient](../../../Analysis/real-functions/multivariable-calculus/gradient/has-deriv-at-line-of-has-fderiv-at.md): the directional differential $v\cdot\nabla$ uses the Euclidean pairing.
- [Nondivergence-form second-order uniformly elliptic operator](../../../Analysis/partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/elliptic-fredholm-regularity-and-maximum-principles/nondivergence-uniformly-elliptic-operator.md): the type test concerns the principal coefficient matrix at the point. A uniform ellipticity constant on the entire domain is not assumed.

## Proof depends on

- [Quadratic form of a rank-one operator](../../../Probability/linear-models-multivariate/panel-data-models/generalized-estimating-equations/inner-rank-one-apply.md): the matrix for $Q$ is $c^2 I-vv^{\mathsf T}$. In the flow direction the rank-one term has eigenvalue $|v|^2$, and it vanishes on the orthogonal complement. For $v=0$, $Q=c^2|\xi|^2$ directly.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=24), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §1.3.3, stationary gas flow, (1.3.20)–(1.3.23) and the three type cases, pp. 13–14. The sign convention here follows the displayed (1.3.23) and the signs in the ensuing classification.

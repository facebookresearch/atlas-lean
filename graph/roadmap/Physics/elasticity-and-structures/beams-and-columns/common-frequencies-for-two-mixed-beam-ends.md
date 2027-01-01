# A hinged beam has the same positive frequencies with a clamp or a free end opposite

Take a uniform beam of length $L>0$ satisfying $u_{tt}+Ku_{xxxx}=0$, $K>0$. Measure $s$ from the simply supported (hinged) end, where the shape $X$ satisfies $X(0)=X^{\prime\prime}(0)=0$. At $s=L$ impose either a clamp ($X=X^{\prime}=0$) or a free end ($X^{\prime\prime}=X^{(3)}=0$). Shapes are complex-valued functions on $[0,L]$, four times continuously differentiable up to the endpoints, with one-sided derivatives there. A complex number $\lambda$ is a spatial eigenvalue when $X^{(4)}=\lambda X$ has a nonzero solution $X$ satisfying the endpoint conditions; these solutions and $0$ form its eigenspace. A mode is a solution $u=X(s)T(t)$ of the beam equation with $X$ a nonzero element of an eigenspace and $T$ twice differentiable, its time factor; the zero-frequency modes are those with $\lambda=0$. The positive frequencies in the two problems coincide, but their shapes and their zero-frequency modes do not.

For each integer $j\ge1$ there is one root $z_j$ of $\tan z=\tanh z$ in $(j\pi,j\pi+\pi/4)$ and there are no other positive roots. The angular frequency is $\sqrt K\,(z_j/L)^2$. Set $\beta=z_j/L$ and $d=\sin z_j/\sinh z_j$. Up to a nonzero constant the shapes are

$$
X_{\mathrm{clamp}}(s)=\sin(\beta s)-d\sinh(\beta s),\qquad X_{\mathrm{free}}(s)=\sin(\beta s)+d\sinh(\beta s).
$$

Each positive eigenspace is one-dimensional. Only the hinged–free problem has a zero eigenspace: it consists of the multiples of $s$, with affine time factors. Neither problem has a negative spatial eigenvalue.

## Depends on

- [Is Clamped Free](beam-modes-simply-supported-mode-and-clamped-fre/is-clamped-free.md)
- [Continuous differentiability on a set](../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)

## Proof depends on

- [Integral of a derivative on an ordered interval](../../../Analysis/real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md)
- [Mode Family iterated Deriv four](beam-modes-simply-supported-mode-and-clamped-fre/mode-family-iterated-deriv-four.md)
- [Mean value theorem for real functions](../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md)

## Expansion

A good expansion links:

- The energy identity $\lambda\int_0^L|X|^2=\int_0^L|X^{\prime\prime}|^2$ for a solution of $X^{(4)}=\lambda X$ with hinged–clamped or hinged–free endpoint conditions.
- Uniqueness of solutions of a linear system with constant coefficients on a closed interval, given their value at one point.
- The solutions of $X^{(4)}=\beta^4X$ with $\beta>0$ on an interval are exactly the combinations of $\sin(\beta s)$, $\cos(\beta s)$, $\sinh(\beta s)$ and $\cosh(\beta s)$.
- The positive roots of $\tan z=\tanh z$: one in each interval $(j\pi,j\pi+\pi/4)$, $j\ge1$, and no others.
- [Intermediate value theorem](../../../Analysis/real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md), for continuous real functions on a closed interval.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=152), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026). The clamped–hinged configuration is posed as an exercise in the Problems to Sections 4.1 and 4.2, Problem 6, and the hinged–free configuration in Problem 8, printed p. 142, using the beam equation and hinged traces in Problems 3–4 on p. 141.

The main result is derived here.

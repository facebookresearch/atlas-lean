# A hinged beam has the same positive frequencies with a clamp or a free end opposite

Take a uniform beam of length $L>0$ satisfying $u_{tt}+Ku_{xxxx}=0$, $K>0$. Measure $s$ from the simply supported (hinged) end, where the shape $X$ satisfies $X(0)=X^{\prime\prime}(0)=0$. At $s=L$ impose either a clamp ($X=X^{\prime}=0$) or a free end ($X^{\prime\prime}=X^{(3)}=0$). The positive frequencies in the two problems coincide, but their shapes and their zero-frequency modes do not.

For each integer $j\ge1$ there is one root $z_j$ of $\tan z=\tanh z$ in $(j\pi,j\pi+\pi/4)$ and there are no other positive roots. The angular frequency is $\sqrt K\,(z_j/L)^2$. Set $\beta=z_j/L$ and $d=\sin z_j/\sinh z_j$. Up to a nonzero constant the shapes are

$$
X_{\mathrm{clamp}}(s)=\sin(\beta s)-d\sinh(\beta s),\qquad X_{\mathrm{free}}(s)=\sin(\beta s)+d\sinh(\beta s).
$$

Each positive eigenspace is one-dimensional. Only the hinged–free problem has a zero eigenspace: it consists of the multiples of $s$, with affine time factors. Neither problem has a negative spatial eigenvalue.

## Depends on

- [Is Clamped Free](beam-modes-simply-supported-mode-and-clamped-fre/is-clamped-free.md): the clamp fixes displacement and slope, whereas the free end fixes curvature and third derivative. These are endpoint conditions independent of which end is called left.
- [Continuous differentiability on a set](../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md): the spatial equation $X^{(4)}=\lambda X$ is meant for a $C^4$ profile up to the endpoints with one-sided traces.

## Proof depends on

- [Integral of a derivative on an ordered interval](../../../Analysis/real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md): integrating the derivative of $\overline X X^{(3)}-\overline X^{\prime} X^{\prime\prime}$ gives $\lambda\int_0^L |X|^2=\int_0^L |X^{\prime\prime}|^2$ because both boundary expressions vanish. Hence the eigenvalue is real nonnegative. At zero the shape must be affine; the hinge leaves only $X=cs$. The other clamp kills $c$ and the free traces do not. Substitution into the beam equation gives $T^{\prime\prime}=0$ for the surviving mode.
- [Mode Family iterated Deriv four](beam-modes-simply-supported-mode-and-clamped-fre/mode-family-iterated-deriv-four.md): for $\lambda=\beta^4>0$ the sine, cosine, hyperbolic sine and hyperbolic cosine solutions span the fourth-order equation: their value and first three derivative columns at zero are independent and the constant-coefficient initial-value system has unique solutions. The hinge eliminates both cosine coefficients. With $X=A\sin(\beta s)+B\sinh(\beta s)$ and $z=\beta L$, the clamp forces $B/A=-\sin z/\sinh z$ and the remaining trace gives $\sin z\cosh z=\cos z\sinh z$. The free traces give $B/A=+\sin z/\sinh z$ and the same determinant equation. A nonzero solution requires $A\ne0$, and $\cos z=0$ is never a root. The time equation is $T^{\prime\prime}+K\beta^4 T=0$.
- [Mean value theorem for real functions](../../../Analysis/real-functions/differential-calculus/mean-value-theorem.md): on every positive branch of the tangent, $\tan z-\tanh z$ is strictly increasing since $\sec^2 z-\operatorname{sech}^2 z>0$ for $z>0$. It is positive on $(0,\pi/2)$, starting from zero. On the branches starting at $j\pi$ for $j\ge1$, it is negative there and positive at $j\pi+\pi/4$. The intermediate value theorem and strict increase give the stated single root. On the intervening intervals the tangent is nonpositive while $\tanh z>0$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=152), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026). The clamped–hinged configuration is posed as an exercise in the Problems to §4.2, Problem 6, and the hinged–free configuration in Problem 8, printed p. 142, using the beam equation and hinged traces in Problems 3–4 on p. 141. The common root equation and the distinction at zero are obtained by solving the two endpoint systems.

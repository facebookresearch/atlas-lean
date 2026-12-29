# Regular Lane–Emden solutions from the centre

Let $n\ge 0$ be real and $0<b\le\infty$. A regular positive solution is a positive function $\theta$ on $[0,b)$, of class $C^1$ there and $C^2$ on $(0,b)$, satisfying

$$
\theta(0)=1,\qquad \theta'(0^+)=0,\qquad
\theta''(\xi)+\frac{2}{\xi}\theta'(\xi)+\theta(\xi)^n=0\quad(0<\xi<b).
$$

Powers are real powers of positive numbers; in particular the last term is $1$ when $n=0$. Equivalently, $\theta$ is continuous and positive on $[0,b)$, equals $1$ at the centre and satisfies

$$
\theta(\xi)=1-\int_0^\xi s(1-s/\xi)\theta(s)^n\,ds\qquad(0<\xi<b).
$$

**Theorem.** For each such $n$ there is a unique maximal regular positive solution $\theta_n$ on an interval $[0,\xi_1)$, where $0<\xi_1\le\infty$ depends on $n$. Every regular positive solution has $b\le\xi_1$ and is the restriction of $\theta_n$. As $\xi\downarrow0$,

$$
\theta_n(\xi)=1-\frac{\xi^2}{6}+\frac{n\xi^4}{120}+O(\xi^6).
$$

The error is bounded in absolute value by a constant depending on $n$ times $\xi^6$ near zero. Maximality here concerns positivity, not continuation through a zero.

## Depends on

- [Lane–Emden equation of a polytropic star](lane-emden-equation.md): the dimensionless equation and central data. Only the differential equation, not the stellar scaling for $n>0$, is used at $n=0$.
- [Continuous differentiability on a set](../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Real powers](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow.md)
- [Oriented interval integral](../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md) with Lebesgue measure
- [Volterra kernel](../regular-lane-emden-solutions-at-the-center/k.md): the kernel does not depend on the index.

## Proof depends on

- [Integral of a derivative](../../../Analysis/real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md) and [differentiation at the upper limit](../../../Analysis/real-functions/integration/derivative-of-an-interval-integral-at-the-upper-endpoint.md) for the two formulations
- [Integral of the kernel](../regular-lane-emden-solutions-at-the-center/kernel-integral.md) for the uniform contraction estimate
- [Existence](../../../Analysis/fixed-point-theory/banach-contraction-principle/fixed-point-is-fixed-pt.md) and [uniqueness](../../../Analysis/fixed-point-theory/banach-contraction-principle/fixed-point-unique.md) of a fixed point of a contraction
- [Taylor's theorem with remainder](../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/taylor-theorem-with-lagrange-remainder.md) for the power near $1$
- [Picard–Lindelöf theorem](../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/picard-iteration/picard-lindelof-theorem.md) away from the centre while the solution is positive

## Expansion

The centre requires a local fixed point on continuous functions close to $1$, identification of that fixed point with a regular solution, and a remainder estimate after substituting the expansion back into the integral equation. Uniqueness on overlaps then allows the positive solutions to be joined on the union of their intervals. The ordinary first-order system for $(\theta,\theta')$ applies only at positive radii.

For $n=3$, compare [local existence and uniqueness for the integral equation](../regular-lane-emden-solutions-at-the-center/exists-unique-local-sol.md), [the classical formulation](../differential-and-integral-lane-emden-equations/local-classical-exists-unique.md) and [global continuation of the cubic equation](global-continuation.md). The last result allows changes of sign and is not a continuation theorem for arbitrary real powers.

## Sources

The result is derived here from the stated initial data and equation. The reference to Chandrasekhar is background, not verification of the expansion.

- ATLAS, *Lane–Emden solutions have a first zero below index 5*, initial-value problem, Theorem, part 1, and Expansion, step 1 (revision `5c9277465d97a360f70733c75b6c137c970388b6`).
- Background reference from that page: S. Chandrasekhar, *An Introduction to the Study of Stellar Structure*, University of Chicago Press (1939), Chapter IV (not read; unverified).

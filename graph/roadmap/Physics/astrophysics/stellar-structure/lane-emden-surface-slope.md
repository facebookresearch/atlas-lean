# Monotonicity and surface slope of the Lane–Emden solution

For a real index $n\ge0$, let $\theta_n$ be the [maximal regular positive solution](lane-emden-regular-centre.md) on $[0,\xi_1)$, normalised by $\theta_n(0)=1$ and $\theta_n'(0^+)=0$. Then $\theta_n$ is strictly decreasing on that interval and

$$
-\xi^2\theta_n'(\xi)=\int_0^\xi s^2\theta_n(s)^n\,ds>0\qquad(0<\xi<\xi_1).
$$

**If $\xi_1<\infty$**, then $\theta_n(\xi)\to0$ as $\xi\uparrow\xi_1$. Set $\theta_n(\xi_1)=0$. The left derivative of this extension exists, equals the limit of the interior derivatives and is strictly negative:

$$
\theta_n'(\xi_1^-)=\lim_{\xi\uparrow\xi_1}\theta_n'(\xi)
=-\frac{\omega_n}{\xi_1^2},\qquad
\omega_n:=\lim_{\xi\uparrow\xi_1}\int_0^\xi s^2\theta_n(s)^n\,ds\in(0,\infty).
$$

The integrals use only positive values of $\theta_n$, including when $n=0$. The assertion does not assume uniqueness of a continuation from zero.

## Depends on

- [Regular Lane–Emden solutions from the centre](lane-emden-regular-centre.md): the solution and its maximal positive interval
- [Real powers](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow.md)
- [Oriented interval integral](../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md) with Lebesgue measure

## Proof depends on

- [Regular Lane–Emden solutions from the centre](lane-emden-regular-centre.md): the differential equation, central regularity and maximality
- [Integral of a derivative](../../../Analysis/real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md) applied to the radial flux
- [Positivity of real powers](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow-pos-of-pos.md) for positive bases
- [Monotonicity of real powers in the base](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow-le-rpow.md) for the bound by $1$
- [Mean value theorem](../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md) for strict decrease and the left derivative
- [Endpoint criterion for extending an ODE solution](../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/maximal-solutions-and-global-existence/endpoint-criterion-for-extending-an-ode-solution.md) for the pair $(\theta_n,\theta_n')$ on the open interval $(0,\xi_1)$

## Expansion

The flux identity requires the zero limit of $\xi^2\theta_n'(\xi)$ at the centre. At a finite endpoint the decreasing profile and the increasing integral both need finite limits; the integrand lies between $0$ and $s^2$. A positive limiting profile would give regular endpoint data inside the region of positive radius and positive profile, contradicting maximality. The derivative limit must also control the difference quotients at the surface.

For $n=3$, [the profile of a regular cubic solution](profile-of-regular-solution.md) gives regularity up to the first zero starting from a global solution. For such a profile the [mass integral identity](../ideal-white-dwarf-mass-scaling/mass-integral.md) includes the surface itself.

## Sources

The result is derived here from the regular solution and its maximality. The finite-endpoint assertion needs no equation beyond the positive interval.

- ATLAS, *Lane–Emden solutions have a first zero below index 5*, Theorem, parts 1–2, and Expansion, steps 1–2 (revision `5c9277465d97a360f70733c75b6c137c970388b6`).
- Background reference from that page: S. Chandrasekhar, *An Introduction to the Study of Stellar Structure*, University of Chicago Press (1939), Chapter IV (not read; unverified).

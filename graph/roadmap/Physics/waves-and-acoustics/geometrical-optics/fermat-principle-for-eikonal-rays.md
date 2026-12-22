# Fermat's principle for eikonal rays

Consider the ray model of an isotropic, non-dispersive medium at rest. Its smooth speed $c:\mathbb R^3\to(0,\infty)$ is independent of time. Take the local dispersion law $\Omega(x,\mathbf k)=c(x)|\mathbf k|$, where $\Omega$ denotes angular frequency, $x$ is position, $\mathbf k\in\mathbb R^3\setminus\{0\}$ is the wavevector and $|\cdot|$ is the Euclidean norm.

In an open region $D\subseteq\mathbb R^3$ let $\tau:D\to\mathbb R$ be a $C^2$ travel-time function satisfying the eikonal equation

$$
|\nabla\tau(x)|=1/c(x)\qquad(x\in D).
$$

Let $T>0$ and let $X:[0,T]\to D$ be a $C^1$ ray parametrised by time, meaning that

$$
\dot X(t)=c(X(t))^2\nabla\tau(X(t)).
$$

For a $C^1$ path $Y:[0,T]\to D$ define its travel time by

$$
\mathcal T[Y]=\int_0^T \frac{|\dot Y(t)|}{c(Y(t))}\,dt.
$$

The travel time is stationary along $X$ with its endpoints fixed: for every $C^1$ variation $h:[0,T]\to\mathbb R^3$ with $h(0)=h(T)=0$,

$$
\left.\frac{d}{d\varepsilon}\mathcal T[X+\varepsilon h]\right|_{\varepsilon=0}=0.
$$

## Depends on

- [Oriented interval integral](../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md), with Lebesgue measure for the travel time.

## Proof depends on

- [Directional derivative from the gradient](../../../Analysis/real-functions/multivariable-calculus/gradient/has-deriv-at-line-of-has-fderiv-at.md), for varying the speed along the path.
- [Derivative of the norm away from zero](../../../Analysis/hilbert-spaces/derivatives-of-the-norm/has-fderiv-at-norm.md), for the speed of a varied path.
- [Differentiation under an integrable derivative bound](../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md), for varying the travel-time integral.
- [Integrating a derivative between ordered endpoints](../../../Analysis/real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md), for the endpoint term.

## Related topics

- [Snell's law from stationarity at a plane interface](refractive-snell-from-stationary.md)
- [The two-speed formulation of Snell's law](../../../EarthScience/solid-earth-geophysics/seismic-travel-times-and-snell-s-law/snell-from-stationary.md)

## Sources

- S. W. Rienstra and A. Hirschberg, [*An Introduction to Acoustics*](https://web.archive.org/web/20260919233706/https://sjoerdr.win.tue.nl/papers/boek.pdf#page=246), Eindhoven University of Technology, 6 September 2026, §8.6, (8.64), (8.67) and (8.70), pp. 237–239. We take their positive-frequency eikonal model as given, writing $x$ for the spatial variable and $\Omega$ for the local dispersion law.
- L. Demanet, [*Topics in Applied Mathematics: Waves and Imaging*, Chapter 2](https://ocw.mit.edu/courses/18-325-topics-in-applied-mathematics-waves-and-imaging-fall-2015/ef8d8479be54561827f93c7006e2a040_MIT18_325F15_Chapter2.pdf), MIT OpenCourseWare 18.325, Fall 2015, §2.1, pp. 43–46, (2.3), and §2.2, pp. 47–49, (2.7), the ray system and the fixed-endpoint functional. We impose the eikonal equation on a single smooth branch and use the interval $[0,T]$ instead of $[0,1]$ for the path parameter.
- Lord Rayleigh, [*The Theory of Sound*, vol. II](https://archive.org/details/theoryofsound02raylrich/page/126/mode/2up), 2nd ed., Macmillan, 1896, §286, p. 126, unnumbered first-variation formula for refraction. We write $c$ for Rayleigh's $V$ and state stationarity, not a minimum.

# The complex integral through the Jordan parts of the real and imaginary parts

Let $X$ be a measurable space and $\nu$ a complex measure on $X$. Its real and imaginary parts $s(E)=\operatorname{Re}\nu(E)$ and $t(E)=\operatorname{Im}\nu(E)$ are finite signed measures; let $s=s^+-s^-$ and $t=t^+-t^-$ be their Jordan decompositions into finite positive measures. For a complex measure $\nu$ and a bounded measurable $f$, $I_\nu(f)=\int f\,d\nu$ is the integral pairing of the linked page. Then for every bounded measurable $f\colon X\to\mathbb C$,

$$
I_\nu(f)=\int f\,ds^+-\int f\,ds^-+i\int f\,dt^+-i\int f\,dt^- ,
$$

each integral on the right being a Bochner integral of the bounded function $f$ against a finite positive measure.

## Depends on

- [Integral pairing of a bounded measurable function and complex measure](complex-integral.md)
- [Jordan decomposition of a finite signed measure](../jordan-decomposition-of-signed-measures/to-signed-measure-to-jordan-decomposition.md)
- [Bochner integral](../../integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Complex integral of a characteristic function](complex-integral-indicator.md): both sides give $\nu(E)=s(E)+it(E)$ at an indicator $f=\mathbf 1_E$.
- [Additivity of the bounded complex integrand](complex-integral-add.md): additivity in $f$ of the left side.
- [Complex homogeneity of the bounded integrand](complex-integral-smul.md): complex homogeneity in $f$ of the left side.
- [Additivity of the integral of integrable functions](../../integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-add.md): additivity of each integral on the right.
- [Homogeneity of the integral](../../integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-smul.md): homogeneity of each integral on the right.
- [Total-variation norm bound for a bounded complex integral](norm-complex-integral-le.md): the left side is bounded by $\|f\|_\infty|\nu|(X)$.
- [Norm of an integral](../../integration/nonnegative-lebesgue-integral/lebesgue-integral/norm-integral-le-integral-norm.md): each term on the right is bounded by $\|f\|_\infty$ times a finite mass.
- [The standard simple approximations converge uniformly where the function is bounded](../../integration/approximation-by-simple-functions/eapprox-sub-lt-of-le.md): applied to the positive and negative parts of $\operatorname{Re}f$ and $\operatorname{Im}f$, simple functions approximate $f$ uniformly.
- [Integral of a constant on a set](../../integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-indicator-const.md): at $c=1$: the lower integral of $\mathbf 1_E$ against a finite positive measure $\mu$ is $\mu(E)$.
- [Integral of a nonnegative integrable function](../../integration/nonnegative-lebesgue-integral/lebesgue-integral/of-real-integral-eq-lintegral-of-real.md): passes from that lower integral to the real Bochner integral of the nonnegative integrable indicator.
- [Passing a continuous linear map through a Bochner integral](../../integration/bochner-integration-and-integrability/continuous-linear-maps-commute-with-integration/passing-a-continuous-linear-map-through-a-bochne.md): the isometric real-linear inclusion $\mathbb R\to\mathbb C$ passes through the integral, giving the complex Bochner integral.

## Expansion

- Formalize the identity, derived here.

## Sources

- Derived here.

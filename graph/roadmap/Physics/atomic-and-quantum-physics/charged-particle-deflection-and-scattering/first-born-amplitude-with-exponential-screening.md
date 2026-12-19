# First Born amplitude with exponential screening

Let $m,\hbar,k,a>0$ and $\kappa\in\mathbb R\setminus\{0\}$. For elastic scattering at wave number $k$ and angle $0<\theta<\pi$, set $q=2k\sin(\theta/2)$. For the exponentially screened potential $V_a(r)=\kappa e^{-r/a}/r$ at radius $r>0$, the radial first Born amplitude is

$$
f_{B,a}(\theta)=-\frac{2m}{\hbar^2 q}\int_0^\infty rV_a(r)\sin(qr)\,dr
=-\frac{2m\kappa}{\hbar^2(q^2+a^{-2})}.
$$

Here $m$ is the mass in the relative motion equation and $a$ is the screening length.

## Depends on

- [Lebesgue measure on the real line](../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)

## Proof depends on

- [Integrability of a decaying complex exponential](../../../Analysis/real-functions/integration/evaluations-of-definite-and-improper-integrals/improper-integrals/integrability-of-a-decaying-complex-exponential.md)
- [Integral of a decaying complex exponential](../../../Analysis/real-functions/integration/evaluations-of-definite-and-improper-integrals/improper-integrals/integral-of-a-decaying-complex-exponential.md)

## Sources

- P. Collas, [*Coulomb scattering in the Born approximation and the use of generalized functions*](https://arxiv.org/pdf/2102.13105v1), [arXiv:2102.13105v1](https://arxiv.org/abs/2102.13105), §2, (2.1)–(2.6), p. 2, for the radial Born integral, momentum transfer and charge signs; (2.8)–(2.9), p. 3, for the screen; (2.11)–(2.12), p. 4, for its integral before taking the limit. The inverse length is $1/a$ and the paper uses $\hbar=1$.

# The free covariance in two dimensions and its regularizations

Let $m>0$, and let

$$
C(x)=\int_0^\infty\frac1{4\pi t}\,e^{-m^2t-|x|^2/4t}\,dt\qquad(x\in\mathbb R^2,\ x\ne0)
$$

be the integral kernel of $(-\Delta+m^2)^{-1}$ on $\mathbb R^2$. Let $\chi\in C_c^\infty(\mathbb R^2)$ be even with $\chi\ge0$ and $\int\chi=1$, and for $\kappa,\kappa'\ge1$ put $\chi_\kappa(x)=\kappa^2\chi(\kappa x)$, $C_{\kappa,\kappa'}=\chi_\kappa*C*\chi_{\kappa'}$ and $c_\kappa=C_{\kappa,\kappa}(0)$. Then $C$ is positive and belongs to $L^p(\mathbb R^2)$ for $1\le p<\infty$, and there are constants $a>0$ and $c$, which depend on $m$ and $\chi$ only, such that for all $\kappa,\kappa'\ge1$

$$
a\log\kappa-c\le c_\kappa\le c\,(1+\log\kappa),\qquad
\|C_{\kappa,\kappa'}\|_{L^4(\mathbb R^2)}\le\|C\|_{L^4(\mathbb R^2)},\qquad
\|C_{\kappa,\kappa'}-C\|_{L^4(\mathbb R^2)}\le c\,\min(\kappa,\kappa')^{-1/4}.
$$

In particular $c_\kappa\to\infty$ as $\kappa\to\infty$.

For the [cutoff field](cutoff-phi4-measure-in-a-box.md) $\phi_\kappa=\chi_\kappa*\phi$ in dimension two, $\int\phi_\kappa(x)\phi_{\kappa'}(y)\,d\mu_C=C_{\kappa,\kappa'}(x-y)$, and $c_\kappa$ is the variance of $\phi_\kappa(x)$.

## Depends on

- [Euclidean Gaussian free field measure and Wick ordering](gaussian-free-field-and-wick-ordering.md), for the covariance
- [Cutoff $\phi^4$ measure in a box](cutoff-phi4-measure-in-a-box.md), for the cutoff field

## Proof depends on

- [Fourier transform of a Gaussian on a real inner product space](../../../Analysis/harmonic-analysis/time-frequency-representations/gaussian-fourier-transform.md), for $C$ as the kernel of $(-\Delta+m^2)^{-1}$
- [Parameter derivative of an integral under a dominated derivative](../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md), for the gradient of $C$
- [Tonelli's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md) and [Hölder's inequality for functions with values in $[0, \infty]$](../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/lintegral-mul-le-lp-mul-lq.md), for the $L^4$ norm of an average of functions
- [Nonnegative polar integration on the complex plane](../../../Analysis/real-functions/multivariable-calculus/integration-in-several-variables/integration-in-planar-polar-coordinates/nonnegative-polar-integration-on-the-complex-plane.md), for the integrals of powers of $|x|$ and of $\log(1/|x|)$

## Expansion

A good expansion proves that $C(x)$ is at most a constant plus $\frac1{2\pi}\log(1/|x|)$ and at least a positive multiple of $\log(1/|x|)$ near $0$ and decays exponentially, and that $|\nabla C(x)|\le\frac1{2\pi|x|}$, and derives the $L^4$ bound for translations of $C$ from these bounds.

## Sources

- J. Glimm and A. Jaffe, *Quantum Physics: A Functional Integral Point of View*, 2nd ed., Springer, 1987. https://doi.org/10.1007/978-1-4612-4728-9, §8.5, for the regularization of the covariance and the Wick powers in two dimensions.

The bounds in this form and their proof are derived here.

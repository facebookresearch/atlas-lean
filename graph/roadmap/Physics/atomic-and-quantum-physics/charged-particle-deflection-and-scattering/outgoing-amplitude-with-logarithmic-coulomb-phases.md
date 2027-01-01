# Outgoing amplitude with logarithmic Coulomb phases

Let $m,\hbar,k>0$, $\kappa\in\mathbb R\setminus\{0\}$, $E=\hbar^2 k^2/(2m)$ and $\eta=m\kappa/(\hbar^2 k)$. Consider the regular Coulomb wave for the potential $\kappa/r$, normalized to unit incident amplitude along the positive $z$ axis. Restrict attention to fixed polar angles $0<\theta<\pi$, excluding both the forward and backward directions. Put $z=r\cos\theta$ and $R=k(r-z)$. As $r\to\infty$, the regular wave has the expansion

$$
\psi=e^{i(kz+\eta\log R)}\left(1+\frac{\eta^2}{iR}\right)
+f(\theta)\frac{e^{i(kr-\eta\log(2kr))}}{r}+o(r^{-1}).
$$

The **Coulomb scattering amplitude** is the outgoing coefficient after subtraction of the incident branch through order $1/r$, including its $\eta^2/(iR)$ correction. With $\sigma_0=\operatorname{Arg}\Gamma(1+i\eta)$ it is

$$
f(\theta)=-\frac{\eta}{2k\sin^2(\theta/2)}
\exp\!\left(-i\eta\log\big(\sin^2(\theta/2)\big)+2i\sigma_0\right).
$$

The logarithms are real. This convention fixes the signs of both radial phases.

## Depends on

- [Regular wave for a Coulomb centre](regular-wave-for-a-coulomb-centre.md)
- [Principal argument](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/the-principal-logarithm-of-a-product/principal-argument.md)

## Proof depends on

- [Two branches of Kummer asymptotics on the positive imaginary axis](../../../Analysis/special-functions/hypergeometric-functions/generalized-hypergeometric-series/two-branches-of-kummer-asymptotics-on-the-positive-imaginary-axis.md)
- [Principal value of a complex power](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/the-principal-logarithm-of-a-product/principal-value-of-a-complex-power.md): for the powers of $iR$, with $\operatorname{Log}(iR)=\log R+i\pi/2$.
- [Recurrence of the gamma function](../../../Analysis/special-functions/gamma-function/gamma-function-recurrence.md)
- [Conjugation of the complex gamma function](../../../Analysis/special-functions/gamma-function/euler-gamma-function/conjugation-of-the-complex-gamma-function.md)
- [The complex gamma function has no zeros away from its poles](../../../Analysis/special-functions/gamma-function/gamma-function-no-zeros.md)
- [Imaginary Axis Product](../../../Analysis/special-functions/gamma-function/gamma-one-add-mul-i-mul-gamma-one-sub-mu.md)
- [Addition law for the complex exponential](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/addition-law-for-the-complex-exponential.md)

## Sources

- M. C. Li, [*Spheroidal analysis of Coulomb scattering*](https://vtechworks.lib.vt.edu/server/api/core/bitstreams/558c3697-5405-47b2-9b4b-f0aa1d4ea41a/content#page=6), *J. Math. Phys.* 15 (1974), §3, (3.27), p. 573, for the phase; §4, (4.1), (4.4), (4.6)–(4.7), p. 574, and the comparison preceding (4.20), p. 575, for the two branches and their outgoing coefficient with $A=2\eta$.
- F. W. J. Olver et al. (eds.), *NIST Digital Library of Mathematical Functions*, version 1.2.9 (15 December 2026), [§13.7(i), (13.7.2)](https://dlmf.nist.gov/13.7#E2), upper signs, for the expansion in the argument $iR$ of Li’s (4.1).

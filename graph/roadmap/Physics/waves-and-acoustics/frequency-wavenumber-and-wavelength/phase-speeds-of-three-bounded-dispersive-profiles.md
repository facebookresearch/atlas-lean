# Phase speeds of bounded travelling profiles for three dispersive equations

Let $K>0$ and $u(x,t)=F(x-vt)$ on the real line, where $v$ is real and the complex-valued profile is bounded and classically differentiable to the order of the equation (three, two and four times for the three equations below). Constants are solutions at every speed. The full list of bounded profiles, writing $s=x-vt$, is as follows:

- For $u_t=Ku_{xxx}$ and $v>0$, put $k=\sqrt{v/K}$. The profiles are $A+B\cos(ks)+C\sin(ks)$. For $v\le0$ only constants occur.
- For $u_t=iKu_{xx}$ and $v\ne0$, the profiles are $A+B\exp(i v s/K)$. Thus the signed spatial frequency $v/K$ of the nonconstant term (the real number $q$ in $\exp(iqs)$) has the sign of the speed. For $v=0$ only constants occur.
- For $u_{tt}+Ku_{xxxx}=0$ and $v\ne0$, put $k=|v|/\sqrt K$. The profiles are $A+B\cos(ks)+C\sin(ks)$. At $v=0$ only constants occur.

The coefficients are arbitrary complex numbers in each row. Every nonconstant bounded profile above is periodic; none gives a nonzero profile tending to zero at both spatial ends ($s\to+\infty$ and $s\to-\infty$).

## Depends on

- [Wavenumber k = 2π/λ of a wavelength λ](wavenumber.md)
- [Continuous differentiability on a set](../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Real square root](../../../Analysis/special-functions/elementary-transcendental-functions/real-square-root/sqrt.md)
- [Complex cosine](../../../Analysis/special-functions/elementary-transcendental-functions/real-and-complex-exponential-functions/complex-cosine.md)
- [Complex sine](../../../Analysis/special-functions/elementary-transcendental-functions/real-and-complex-exponential-functions/complex-sine.md)
- [The complex exponential is holomorphic and equal to its own derivative](../../../Analysis/special-functions/elementary-transcendental-functions/real-and-complex-exponential-functions/complex-exponential-derivative.md)

## Proof depends on

- [Chain rule for derivatives of functions of one variable over normed fields](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md)
- [Global existence and uniqueness for homogeneous linear ODEs](../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/exists-unique-has-deriv-at-eq-continuous.md)

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=62), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Problems to §2.3, Problem 9, for the setting: travelling waves $\varphi(x-vt)$ that are bounded (introduction of Problem 9, p. 51), and the three equations with the signs used here, equations (2.3.19)–(2.3.21) of Problem 9(b), printed p. 52. The restriction to $K>0$ is made here. The main result is derived here.

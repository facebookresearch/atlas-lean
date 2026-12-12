# Phase speeds of bounded travelling profiles for three dispersive equations

Let $K>0$ and $u(x,t)=F(x-vt)$ on the real line, where $v$ is real and the complex-valued profile is bounded and classically differentiable to the order of the equation. Constants are solutions at every speed. The full list of bounded profiles, writing $s=x-vt$, is as follows:

- For $u_t=Ku_{xxx}$ and $v>0$, put $k=\sqrt{v/K}$. The profiles are $A+B\cos(ks)+C\sin(ks)$. For $v\le0$ only constants occur.
- For $u_t=iKu_{xx}$ and $v\ne0$, the profiles are $A+B\exp(i v s/K)$. Thus the sign of the nonzero spatial frequency is fixed by the speed. For $v=0$ only constants occur.
- For $u_{tt}+Ku_{xxxx}=0$ and $v\ne0$, put $k=|v|/\sqrt K$. The profiles are $A+B\cos(ks)+C\sin(ks)$. At $v=0$ only constants occur.

The coefficients are arbitrary complex numbers in each row. Every nonconstant bounded profile listed is periodic; none gives a nonzero profile tending to zero at both spatial ends.

## Depends on

- [Wavenumber k = 2π/λ of a wavelength λ](wavenumber.md): a nonzero signed Fourier frequency $k$ in $e^{iks}$ corresponds to spatial period $2\pi/|k|$; the positive wavenumber is its magnitude.
- [Continuous differentiability on a set](../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md): the profile has three, two, or four continuous derivatives respectively; no decay or square integrability is assumed.

## Proof depends on

- [Chain rule for derivatives of functions of one variable over normed fields](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md): differentiate the travelling coordinate to get $u_t=-vF^{\prime}$, $u_{tt}=v^2F^{\prime\prime}$, and the spatial derivatives equal the corresponding profile derivatives. For the first equation the characteristic polynomial is $r(Kr^2+v)$. When $v>0$ its roots are $0,\pm i\sqrt{v/K}$. For $v<0$ the two nonzero real roots give exponentials growing at opposite ends, so boundedness kills both. At $v=0$ the profile is a polynomial of degree at most two, hence constant if bounded.
- [Global existence and uniqueness for homogeneous linear ODEs](../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/exists-unique-has-deriv-at-eq-continuous.md): the profile equations are homogeneous constant-coefficient systems in the derivatives of $F$ (take real and imaginary parts). The exponential solutions for distinct characteristic roots and their polynomial multiples at repeated roots span the initial jets, hence exhaust the solutions by uniqueness. For the second equation the polynomial is $r(iKr+v)$, giving $0,i v/K$ for $v\ne0$; for $v=0$ the profile is affine. For the beam the polynomial is $r^2(Kr^2+v^2)$. If $v\ne0$ the double zero contributes an affine term, whose slope must vanish; the other two roots give the indicated trigonometric functions. If $v=0$ all profiles are polynomials of degree at most three before imposing boundedness. Substitution verifies the surviving profiles. Repeating any point by full periods shows that decay forces every value to be zero.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=62), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Problems to §2.3, Problem 9(b), equations (2.3.19)–(2.3.21), printed p. 52. The classification of bounded travelling profiles is posed as an exercise in Problem 9, introduced on p. 51. The displayed list treats positive $K$ and follows by solving the three profile equations.

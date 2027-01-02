# Single-valued phase on the monopole overlap

Let $V=\{(x,y,z)\in\mathbb R^3:x^2+y^2>0\}$ be the complement of the polar axis. For $p=(x,y,z)\in V$, an azimuth $\varphi$ is any real number satisfying

$$
\exp(i\varphi)=\frac{x+iy}{\sqrt{x^2+y^2}}.
$$

For $c\in\mathbb R$, there is a smooth map $T:V\to U(1)$ such that $T(p)=\exp(ic\varphi)$ for every $p\in V$ and **every** choice of its azimuth if and only if $c\in\mathbb Z$. Here $U(1)$ is the complex unit circle, and smoothness means smoothness of the real and imaginary components. For $c=n\in\mathbb Z$ the map is

$$
T(x,y,z)=\left(\frac{x+iy}{\sqrt{x^2+y^2}}\right)^n.
$$

## Depends on

- [Complex exponential in real coordinates](../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-in-real-coordinates.md)

## Proof depends on

- [Equality of unit-circle exponentials](../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/equality-of-unit-circle-exponentials.md)
- [Integer powers of the unit-circle phase](integer-powers-of-the-unit-circle-phase.md)

## Expansion

Separate independence of the angle representative from smoothness of the integer power on the complement of the axis. Include negative integers and zero.

## Sources

- The overlap criterion is derived here. The angle and integer-power identities are Mathlib's [`Circle.exp_eq_exp`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Complex/Circle.lean#L74-L78) and [`Circle.exp_zsmul`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Circle.lean#L151).

# Rankine vortex with a circular core

In the whole plane take polar coordinates $(r,\theta)$ in an incompressible liquid whose velocity decays to zero at large radius. Suppose the velocity is purely azimuthal, regular at the origin, continuous across $r=a$ and smooth in the interior and exterior of this circle of radius $a>0$. Let the signed vorticity be constant $\omega\ne0$ inside and zero outside.

With $(u,v)=(-\partial_y\psi,\partial_x\psi)$ in Cartesian coordinates and $\psi=0$ at the core boundary, the stream function of this Rankine vortex is

$$
\psi(r)=
\begin{cases}
-\tfrac14\omega(a^2-r^2),&0\le r\le a,\\
-\tfrac12\omega a^2\log(a/r),&r>a.
\end{cases}
$$

## Depends on

- [Euclidean Curl](../euclidean-curl.md)

## Proof depends on

None.

## Sources

- H. Lamb, [*Hydrodynamics*](https://archive.org/details/hydrodynamics00lamb), 6th ed. (1932), Dover printing (1945), Ch. II, Art. 27, combined vortex, p. 29; Ch. VII, Art. 154, (3)–(7), p. 219; Art. 158, (1)–(2), p. 231.

# Bounded complex amplitude for periodic heat conduction

Let $k,\omega,A_0>0$. For a complex temperature field $h(x,t)=X(x)e^{i\omega t}$ in the half-line heat problem, the depth amplitude obeys

$$kX''=i\omega X,\qquad X(0)=A_0.$$

With $\beta=\sqrt{\omega/(2k)}$, the bounded solution on $x\ge0$ is

$$X(x)=A_0 e^{-(1+i)\beta x}.$$

## Depends on

- [Half-line heat problem with sinusoidal surface temperature](sinusoidal-surface-temperature.md)
- [Real square root](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)

## Proof depends on


- [The complex exponential is holomorphic and equal to its own derivative](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md): substitution of the time factor gives the equation for $X$.
- [Decaying exponential tends to zero](../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/tendsto-exp-neg-mul.md): the modulus of the decaying depth factor tends to zero, while that of its reciprocal is unbounded.
- [The exponential product law](../../../LinearAlgebra/determinants-and-matrix-identities/commuting-matrix-exponentials/exponential-product-law.md): the scalar case separates the real and imaginary exponents of each depth mode.
- [Identities of planar rotation matrices](../../../LinearAlgebra/special-matrices/rotation-matrices/rotation-matrix-identities.md): the factor $e^{\pm i\beta x}$ is a rotation and has modulus one.
- [Exponential solutions of the complex heat depth equation](complex-depth-exponential-solutions.md)
- [Global existence and uniqueness for homogeneous linear ODEs](../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/exists-unique-has-deriv-at-eq-continuous.md): a whole-line solution matching $(X(x_0),X'(x_0))$ at a fixed depth $x_0>0$, for the real-linear operator $L(u,v)=(v,i\omega u/k)$ on $\mathbb C^2$.
- [Variation of constants on a compact interval](../../../Analysis/ordinary-differential-equations/variation-of-constants-on-a-compact-interval.md): uniqueness with zero forcing between $x_0$ and any other positive depth, with operator $L$ for increasing depth and $-L$ for decreasing depth.
- [Characteristic roots of the heat depth equation](depth-equation-characteristic-roots.md): the two simple roots of $r^2-i\omega/k$.
- [Scalar homogeneous modes by root multiplicity](../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/duhamel-s-formula/polynomial-forcing-and-characteristic-roots/scalar-homogeneous-modes-by-root-multiplicity.md): the two characteristic exponentials form a complex basis of the whole-line solutions.
- [Continuous maps into a Hausdorff space that agree on a dense set are equal](../../../Topology/general-topology/hausdorff-separation/continuous-maps-agree-on-dense.md): for $X$ continuous on $[0,\infty)$, agreement with the exponential sum on $(0,\infty)$ extends to $x=0$.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), ed. 6, version 6.11, §5.3.2, equation (5.12), p. 290, and the characteristic roots, general solution, boundedness and surface normalization on p. 291.
- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf#page=290), ed. 6, version 6.12 (2026), §5.3.2, p. 290, (5.12) and the depth equation; p. 291, the two-exponential solution, exclusion of the growing term and determination of the remaining coefficient from $X(0)$.

# Displacement of the driven unit string from rest

A string of length one and wave speed one is driven at every point by the force per unit mass $\cos t$. Set

$$
X(x)=\cos x+\frac{1-\cos 1}{\sin 1}\sin x-1
$$

and let $F$ be the odd $2$-periodic extension of $-X$ from $[0,1]$. The displacement

$$
y(x,t)=X(x)\cos t+\frac{F(x+t)+F(x-t)}{2},\qquad 0\le x\le 1,\quad t\ge 0,
$$

satisfies the fixed-end and rest conditions

$$
y(0,t)=y(1,t)=0\quad(t\ge 0),\qquad y(x,0)=y_t(x,0)=0\quad(0\le x\le 1),
$$

where the time derivative at zero is from the right. At every $0<x<1$, $t>0$ with $x+t\notin\mathbb Z$ and $x-t\notin\mathbb Z$, both classical second partial derivatives exist and

$$
y_{tt}(x,t)=y_{xx}(x,t)+\cos t.
$$

The term $p(x,t)=X(x)\cos t$ alone has fixed ends and satisfies $p_{tt}=p_{xx}+\cos t$ throughout $0<x<1$, $t>0$. The reflected term cancels its initial displacement. The sum is defined even when a travelling argument reaches a join of $F$; no twice differentiability is asserted there.

## Depends on

- [Reflected correction for the unit string](unit-string-reflection.md): the second term is the average of the two reflected samples of the negative initial profile.
- [Fixed string under a spatially uniform cosine force](../uniform-harmonic-forcing/uniformly-driven-string.md): the drive and fixed ends have $F_0=\omega=L=a=1$. Only the particular response is used as a classical solution throughout the interior.
- [Partial derivative along a coordinate axis](../../../../Analysis/real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv.md)

## Proof depends on

- [Cosine response profile of a uniformly driven string](../uniform-harmonic-forcing/cosine-response-profile.md): $X(x)\cos t$ is the particular solution with fixed ends in the nonresonant case $\sin 1\ne 0$.
- [Explicit harmonic oscillator solution](../../../classical-mechanics/particles-and-oscillations/harmonic-oscillators-equilibrium-and-spring-netw/oscillator-explicit-solution.md): at fixed $x$, the cosine term has zero initial velocity.
- [Free wave on the smooth pieces of the reflected correction](reflected-free-wave.md): the correction contributes $-X(x)$ at time zero and satisfies the homogeneous equation on the indicated pieces.
- [Derivative of a sum](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/fr-chet-differentiability/sum.md): add the initial velocities and add the second derivatives on each smooth piece.

## Informally uses

- [Free-wave correction for a driven string starting from rest](free-wave-correction.md): this gives the superposition argument. Its hypothesis that the free equation holds throughout the interior is not needed for the pointwise calculation here.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf#page=286), sixth edition, version 6.12, §5.3.1, (5.6)–(5.9), pp. 286–287, [Example 5.3.1, pp. 288–289](https://www.jirka.org/diffyqs/diffyqs.pdf#page=288), especially (5.10), and Figure 5.4, p. 290; [§§4.8.1–4.8.2, pp. 252–254](https://www.jirka.org/diffyqs/diffyqs.pdf#page=252) and [§4.8.4, p. 256](https://www.jirka.org/diffyqs/diffyqs.pdf#page=256) for the classical interpretation of the travelling terms.

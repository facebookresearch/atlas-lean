# Attenuation of a periodic heat flux by a wall

Let a [wall layer](periodic-heat-conduction-through-a-wall.md) have the thickness $L$, the conductivity $\lambda$ and the heat capacity $c$ per volume. Let the surface $x=0$ have a temperature of complex amplitude $\theta_0\ne0$ at the frequency $\omega>0$, and let the surface $x=L$ be kept at a constant temperature, so that its amplitude is $0$. The *decrement factor* $f$ is the modulus of the amplitude of the heat flux at $x=L$, divided by the flux $|\theta_0|\lambda/L$ of steady conduction for the temperature difference $|\theta_0|$. With

$$
s=L\sqrt{\frac{\omega c}{2\lambda}}
$$

it is

$$
f(s)=\Bigl|\frac{(1+i)s}{\sinh((1+i)s)}\Bigr|=\sqrt{\frac{2s^2}{\sinh^2s+\sin^2s}},\qquad
\frac1{f(s)^2}=1+2\sum_{j\ge1}\frac{(2s)^{4j}}{(4j+2)!} .
$$

So $0<f<1$, $f$ is strictly decreasing in $s$, $f(s)\to1$ as $s\to0$, and $f(s)\sim2\sqrt2\,s\,e^{-s}$ as $s\to\infty$: a wall transmits a periodic load less than a steady one, and the less the thicker it is and the faster the load oscillates.

## Depends on

- [Periodic heat conduction through a wall](periodic-heat-conduction-through-a-wall.md)
- [Complex hyperbolic sine](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-hyperbolic-sine.md)

## Proof depends on

- [Periodic heat conduction through a wall](periodic-heat-conduction-through-a-wall.md), item 2
- [Maclaurin series of complex cosine](../../../Analysis/complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/isolated-singularities/singularities-of-elementary-quotients-at-zero/maclaurin-series-of-complex-cosine.md), for $\cos y$ and for $\cosh y=\cos(iy)$

## Expansion

A source check compares the definition of the decrement factor with the cited book; other definitions compare temperatures or include surface resistances. The proof uses the power series of $\cosh y-\cos y$.

## Sources

- H. S. Carslaw and J. C. Jaeger, *Conduction of Heat in Solids*, 2nd ed., Oxford University Press, 1959, Chapter III (not read; unverified), for periodic temperatures in a slab, as background.

The formula with the power series and its proof are derived here.

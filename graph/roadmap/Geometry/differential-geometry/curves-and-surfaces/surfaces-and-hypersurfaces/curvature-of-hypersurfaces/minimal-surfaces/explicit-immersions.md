# Polynomial and exponential minimal immersions

Two choices of the holomorphic data give very different pictures. Polynomial data give Enneper’s immersion, regular even where its horizontal projection loses rank, but not globally embedded. Exponential data untwist the radial coordinate of a helicoid. Taking a different real part of the same complex primitive connects its metric with that of a catenoid patch.

## Expansion

- In the triple $\tfrac12 f(1-g^2,i(1+g^2),2g)$ take $f=2$, $g=z=u+iv$, integrate from zero and reflect the second spatial coordinate. The result is $X=(u-u^3/3+uv^2,\ v-v^3/3+u^2v,\ u^2-v^2)$. With $f=1$ instead, the position is half this size, not the same normalisation.
- Write $s=1+u^2+v^2$. The coordinate vectors are perpendicular with squared lengths $s^2$; hence the rank is two everywhere, including $u^2+v^2=1$ where the horizontal projection has zero Jacobian. The oriented unit normal is $(-2u,2v,1-u^2-v^2)/s$.
- Pairing this normal with the three second derivatives gives $(b_{uu},b_{uv},b_{vv})=(2,0,-2)$. Thus the two principal curvatures are $2/s^2$ and $-2/s^2$, and $K=-4/s^4$ while $H=0$. Local embeddedness does not make $X$ an embedding: $(\sqrt3,0)$ and $(-\sqrt3,0)$ map to the same point $(0,0,3)$ with different tangent planes.
- For $f=e^{-z}$ and $g=-i e^z$ the primitive vanishing at zero is $B=(\sinh z,-i(\cosh z-1),-iz)$. Its real part is $(\sinh u\cos v,\sinh u\sin v,v)$; the change of radial parameter $r=\sinh u$ identifies the disc example with a patch of a right helicoid (height $v$ at angle $v$, hence a rise of $2\pi$ per full turn).
- On the parameter disc, $\operatorname{Re}(e^{it}B)$ is a continuous family of minimal immersions with the same metric: multiplication by a unit scalar preserves nullity and the Hermitian length of $B'$. The endpoints at $t=0$ and $t=-\pi/2$ are the helicoid patch and $\operatorname{Im}B=(\cosh u\sin v,1-\cosh u\cos v,-u)$, a catenoid patch up to rigid motion. This compares local metrics, not the two complete surfaces by a global isometry.

## Depends on

- [Immersions from holomorphic null data](null-data.md)

## Sources

- Frédéric Paulin, [*Introduction topologique à la géométrie*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf), M1, 2025–26, §8.5, pp. 338–341 and E.95, solution pp. 362–363 (Enneper parametrisation and its fundamental forms); 2022 final, III(3e), pp. 370, 401 (exponential primitive). The double point is obtained by substituting in the polynomial, and the phase family by taking real parts of that explicit primitive; p. 340 mentions the deformation without computing it.
- Anton Petrunin and Sergio Zamora Barrera, [*What is differential geometry? Curves and surfaces*](https://arxiv.org/pdf/2012.11814v7), exercises 11.8–11.9, p. 101 (the catenoid equation and a ruled helicoid parametrisation for comparison, not a construction of the family).

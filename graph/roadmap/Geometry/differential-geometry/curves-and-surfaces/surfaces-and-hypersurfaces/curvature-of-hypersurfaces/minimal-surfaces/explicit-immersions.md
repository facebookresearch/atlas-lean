# Polynomial and exponential minimal immersions

Two choices of the holomorphic data give very different pictures. Polynomial data give Enneper’s immersion, regular even where its horizontal projection loses rank, but not globally embedded. Exponential data untwist the radial coordinate of a helicoid. Taking a different real part of the same complex primitive connects its metric with that of a catenoid patch.

## Expansion

- Prove that integrating $\tfrac12 f(1-g^2,i(1+g^2),2g)$ from zero with $f=2$ and $g=z=u+iv$, and reflecting the second spatial coordinate, gives $X(u,v)=(u-u^3/3+uv^2,\ v-v^3/3+u^2v,\ u^2-v^2)$ (not covered in Paulin, 2025, solution of E.95, pp. 362–363).
- Prove that replacing $f=2$ by $f=1$ in this construction gives $X/2$ (not covered in Paulin, 2025, solution of E.95, pp. 362–363).
- Prove that pairing $\nu=(-2u,2v,1-u^2-v^2)/(1+u^2+v^2)$ with the second derivatives of $X$ gives $(b_{uu},b_{uv},b_{vv})=(2,0,-2)$ (not covered in Paulin, 2025, solution of E.95, pp. 362–363).
- Prove that the Gaussian curvature of $X$ is $K=-4/(1+u^2+v^2)^4$ (not covered in Paulin, 2025, solution of E.95, pp. 362–363).
- Prove that $X$ is locally an embedding (not covered in Paulin, 2025, solution of E.95, pp. 362–363).
- Prove that $X(\sqrt3,0)=X(-\sqrt3,0)=(0,0,3)$ (not covered in Paulin, 2025, solution of E.95, pp. 362–363).
- Prove that the tangent planes of $X$ at parameters $(\sqrt3,0)$ and $(-\sqrt3,0)$ are different (not covered in Paulin, 2025, solution of E.95, pp. 362–363).
- Prove that $X$ is not a global embedding (not covered in Paulin, 2025, solution of E.95, pp. 362–363).
- Prove that the primitive vanishing at zero of $\tfrac12 f(1-g^2,i(1+g^2),2g)$ for $f=e^{-z}$ and $g=-ie^z$ is $B(z)=(\sinh z,-i(\cosh z-1),-iz)$ (not covered in Paulin, 2025, §8.5, p. 340).
- Prove that $\operatorname{Re}B(u+iv)=(\sinh u\cos v,\sinh u\sin v,v)$ (not covered in Paulin, 2025, §8.5, p. 340).
- Prove that the change of parameter $r=\sinh u$ identifies $\operatorname{Re}B$ on the parameter disc with a patch of a right helicoid (not covered in Paulin, 2025, §8.5, p. 340).
- Prove that the parametrisation $(r,v)\mapsto(r\cos v,r\sin v,v)$ has a vertical rise of $2\pi$ per full turn (not covered in Paulin, 2025, §8.5, p. 340).
- Prove that multiplication of $B'$ by $e^{it}$ for $t\in\mathbb R$ preserves its nullity (not covered in Paulin, 2025, §8.5, p. 340).
- Prove that multiplication of $B'$ by $e^{it}$ for $t\in\mathbb R$ preserves its Hermitian length (not covered in Paulin, 2025, §8.5, p. 340).
- Prove that $\operatorname{Re}(e^{it}B)$ on the parameter disc is a continuous family of minimal immersions (stated without proof in Paulin, 2025, §8.5, p. 340).
- Prove that the metric induced by $\operatorname{Re}(e^{it}B)$ on the parameter disc is independent of $t$ (not covered in Paulin, 2025, §8.5, p. 340).
- Prove that the member at $t=0$ is the helicoid patch parametrised by $\operatorname{Re}B$ (not covered in Paulin, 2025, §8.5, p. 340).
- Prove that the member at $t=-\pi/2$ is $\operatorname{Im}B=(\cosh u\sin v,1-\cosh u\cos v,-u)$ (not covered in Paulin, 2025, §8.5, p. 340).
- Prove that this parametrisation $\operatorname{Im}B$ gives a catenoid patch up to rigid motion (not covered in Paulin, 2025, §8.5, p. 340).

## Depends on

- [Immersions from holomorphic null data](null-data.md)

## Proof depends on

- [Enneper’s polynomial map is an immersion](enneper-immersion.md)
- [Principal curvatures of Enneper’s immersion](enneper-principal-curvatures.md)

## Sources

- Frédéric Paulin, [*Introduction topologique à la géométrie*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf), M1, 2025–26, §8.5, pp. 338–341 and E.95, solution pp. 362–363 (Enneper parametrisation and its fundamental forms); 2022 final, III(3e), pp. 370, 401 (exponential primitive). The double point is obtained by substituting in the polynomial, and the phase family by taking real parts of that explicit primitive; p. 340 mentions the deformation without computing it.
- Anton Petrunin and Sergio Zamora Barrera, [*What is differential geometry? Curves and surfaces*](https://arxiv.org/pdf/2012.11814v7), exercises 11.8–11.9, p. 101 (the catenoid equation and a ruled helicoid parametrisation for comparison, not a construction of the family).

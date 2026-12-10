# Isoperimetric inequality for plane curves

Let $\gamma$ be a regular piecewise $C^1$ Jordan curve in the Euclidean plane, of length $L$, and let $A$ be the area of the bounded region it encloses. Then $4\pi A\le L^2$, with equality exactly when $\gamma$ traces a circle.

## Idea

Of all closed curves of a given length, the circle encloses the most area. Hurwitz's proof makes this a statement about Fourier series. Parametrise the curve proportionally to arc length by $\theta\in[0,2\pi]$, so that its coordinates $x,y$ have $x'^2+y'^2=L^2/(4\pi^2)$. The enclosed area is the line integral of $x\,dy$, which does not change when $x$ is replaced by $x-\bar x$, with $\bar x$ the mean of $x$. The pointwise bound $2(x-\bar x)y'\le(x-\bar x)^2+y'^2$, followed by Wirtinger's inequality $\int_0^{2\pi}(x-\bar x)^2\,d\theta\le\int_0^{2\pi}x'^2\,d\theta$, bounds twice the area by $\int_0^{2\pi}(x'^2+y'^2)\,d\theta=L^2/(2\pi)$. Equality forces $x$ and $y$ to be first-order trigonometric polynomials whose amplitudes have squared sum $L^2/(4\pi^2)$, so the curve is a circle of radius $L/(2\pi)$.

## Statements

- [Isoperimetric inequality for plane curves](isoperimetric-inequality-for-jordan-curves.md)
- [Equality in the isoperimetric inequality only for circles](equality-only-for-circles.md): the case of equality, proved by the same argument.
- [Area enclosed by a Jordan curve as a line integral](enclosed-area-as-a-line-integral.md): used in the proof to write the area as an integral along the curve.
- [Wirtinger's inequality for periodic functions](wirtinger-inequality-for-periodic-functions.md): the analytic inequality behind Hurwitz's proof.

## Sources

- T. Shifrin, [*Differential Geometry: A First Course in Curves and Surfaces*](https://www.math.uga.edu/sites/default/files/inline-files/ShifrinDiffGeo.pdf#page=32), lecture notes, University of Georgia, version of April 2021, Chapter 1, §3.3, pp. 30–31.
- A. Treibergs, [*Inequalities that Imply the Isoperimetric Inequality*](https://www.math.utah.edu/~treiberg/isoperim/isop.pdf), lecture notes, University of Utah, version of March 4, 2002, p. 2 and §6, pp. 11–14.

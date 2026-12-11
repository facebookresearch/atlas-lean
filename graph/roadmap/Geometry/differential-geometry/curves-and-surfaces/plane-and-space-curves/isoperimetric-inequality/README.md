# Isoperimetric inequality for plane curves

Let $\gamma$ be a simple closed $C^3$ curve in the plane, let $L$ be its length and let $A$ be the area it encloses. Then $4\pi A\le L^2$, and equality holds if and only if $\gamma$ is a circle.

Treibergs states the inequality for regions bounded by a piecewise $C^1$ curve (p. 2).

## Idea

Of all closed curves of a given length, the circle encloses the most area. Traverse the curve with the region on its left, proportionally to arc length, by $\theta\in[0,2\pi]$, so that its coordinates satisfy $x'^2+y'^2=L^2/(4\pi^2)$. The area is then the line integral of $x\,dy$, which does not change when $x$ is replaced by $x-\bar x$, with $\bar x$ the mean of $x$. The pointwise bound $2(x-\bar x)y'\le(x-\bar x)^2+y'^2$, followed by Wirtinger's inequality $\int_0^{2\pi}(x-\bar x)^2\,d\theta\le\int_0^{2\pi}x'^2\,d\theta$, bounds twice the area by $\int_0^{2\pi}(x'^2+y'^2)\,d\theta=L^2/(2\pi)$. In the case of equality, Wirtinger's equality case gives $x=\bar x+a\cos\theta+b\sin\theta$, and equality in the pointwise bound gives $y'=x-\bar x$, so $y=\bar y+a\sin\theta-b\cos\theta$: the curve is the circle of centre $(\bar x,\bar y)$ and radius $\sqrt{a^2+b^2}=L/(2\pi)$.

## Statements

- [Isoperimetric inequality for piecewise $C^1$ Jordan curves](isoperimetric-inequality-for-jordan-curves.md)
- [Equality in the isoperimetric inequality only for circles](equality-only-for-circles.md): the case of equality, proved by the same argument.
- [Area enclosed by a Jordan curve as a line integral](enclosed-area-as-a-line-integral.md): used in the proof to write the area as an integral along the curve.
- [Wirtinger's inequality for periodic functions](wirtinger-inequality-for-periodic-functions.md): the analytic inequality behind Hurwitz's proof.

## Sources

- T. Shifrin, *Differential Geometry: A First Course in Curves and Surfaces*, lecture notes, University of Georgia, version of April 2021, [Chapter 1, §3.3, Theorem 3.10, pp. 30–31](https://www.math.uga.edu/sites/default/files/inline-files/ShifrinDiffGeo.pdf#page=32), for simple closed curves in the chapter’s $C^3$ setting.
- A. Treibergs, *Inequalities that Imply the Isoperimetric Inequality*, lecture notes, University of Utah, version of March 4, 2002, [p. 2](https://www.math.utah.edu/~treiberg/isoperim/isop.pdf#page=2), for the inequality for regions bounded by a piecewise $C^1$ curve, and [§6, pp. 11–14](https://www.math.utah.edu/~treiberg/isoperim/isop.pdf#page=11).

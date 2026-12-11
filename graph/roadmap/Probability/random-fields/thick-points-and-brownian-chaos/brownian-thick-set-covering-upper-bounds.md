# Covering upper bounds for Brownian thick points

A uniform occupation-time tail bound at a single center controls both the dimension of the thick-point sets and the largest disk occupation time over all centers in the unit disk.

For standard planar Brownian motion started at $0$, let $\theta$ be the first hit of the unit circle and $\mu_\theta$ its occupation measure up to $\theta$. For $0<r<1$ and $x\in D(0,1)$, write

$$
h(r)=r^2\bigl(\log(1/r)\bigr)^2,
\qquad
Z_r(x)=\frac{\mu_\theta(D(x,r))}{h(r)}.
$$

For $a>0$ and $0<\eta<a$, there are $C<\infty$ and $r_0>0$ such that, uniformly in $x\in D(0,1)$ and $0<r<r_0$,

$$
\mathbb P\bigl(Z_r(x)\ge a\bigr)\le C r^{a-\eta}.
$$

For each fixed $0<a\le2$, almost surely

$$
\dim_{\mathrm H}\{x\in D(0,1):\limsup_{r\downarrow0}Z_r(x)\ge a\}\le 2-a.
$$

Also, almost surely $\limsup_{r\downarrow0}\sup_{x\in D(0,1)}Z_r(x)\le2$. This last statement bounds the spatial supremum before passing to the small-radius limit.

## Depends on

- [Thick points of planar Brownian occupation time](thick-points-of-planar-brownian-motion.md).
- [Hausdorff measure](../../../MeasureTheory/geometric-measure-theory/hausdorff-measure/d-dimensional-hausdorff-measure/hausdorff-measure.md).

## Proof depends on

- [Disk occupation moments for killed planar Brownian motion](killed-planar-brownian-disc-occupation-moments.md).
- [First Borel–Cantelli lemma](../../foundations/independence-and-zero-one-laws/borel-cantelli-lemmas/first-borel-cantelli-lemma/measure-limsup-at-top-eq-zero.md).

## Proof sketch

Translate each center to the origin and bound the occupation by stopping at the exit from a disk containing the original stopped path. Use geometrically spaced values of $h(r)$ and cover by enlarged disks as in equations (2.9)–(2.13) of the source. Summability of the covering costs gives the dimension bound; summability of the probability that any center is exceptional gives the supremum bound.

## Sources

- A. Dembo, Y. Peres, J. Rosen, and O. Zeitouni, [*Thick points for planar Brownian motion and the Erdős–Taylor conjecture on random walk*](https://doi.org/10.1007/BF02401841), Acta Math. 186 (2001), 239–270, Section 2, equations (2.3), (2.7)–(2.13), pp. 244–246. The tail exponent with an arbitrary loss follows by choosing the scale slack in the exponential bound.

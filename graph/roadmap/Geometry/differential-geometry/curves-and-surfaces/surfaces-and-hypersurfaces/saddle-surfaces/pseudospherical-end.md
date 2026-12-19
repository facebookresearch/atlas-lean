# Area and the missing rim of a pseudosphere

The tractrix pseudosphere swept out for $t>0$, with its rim circle omitted, is a strictly saddle surface of area $2\pi$ with two different ends. One runs out to infinite height; the other approaches an omitted circle after a finite meridian length. Constant curvature $-1$ here does not make the surface the complete hyperbolic plane.

## Expansion

- For $t>0$ rotate the meridian of radius $1/\cosh t$ and height $t-\tanh t$ through one full turn. This gives a smooth embedding of $(0,\infty)\times(\mathbb R/2\pi\mathbb Z)$: height recovers $t$ smoothly and the positive radius recovers the angular point. The unit circle at height zero is not part of the image.
- Measured from the omitted rim, meridian arclength is $u=\log\cosh t$. In $(u,\theta)$ the induced metric of this end is $du^2+e^{-2u}d\theta^2$, with $u>0$; the parallel at $u$ has length $2\pi e^{-u}$.
- The area of the tail $u\ge a$ is $2\pi e^{-a}$ for $a>0$, by integrating its parallel length against meridian arclength. The area of the whole open surface is $2\pi$.
- Points on one meridian approaching $u=0$ are Cauchy for the induced distance but have no limit on the sheet. Towards $u=\infty$ every path escaping through that end has infinite length, since length dominates change in $u$.
- Truncating instead at $u=a>0$ and keeping $u\ge a$ gives a properly embedded noncompact saddle surface with a single circular boundary. The rest lies strictly above the plane of that circle and hence outside its convex hull. Properness alone cannot replace compactness in the boundary hull theorem.

## Depends on

- [The compact saddle and its boundary hull](boundary-bounds.md)
- [Sectional curvature of a tangent plane](../../../differentiable-manifolds/riemannian-geometry/curvature-of-riemannian-manifolds/sectional-curvature.md)
- [Area as Riemannian volume](../../../differentiable-manifolds/riemannian-geometry/riemannian-volume/riemannian-volume.md)
- [Length from the speed of a meridian](../../../../../Analysis/real-functions/multivariable-calculus/integration-in-several-variables/length-of-a-curve/curve-length-eq-integral-norm-deriv.md)

## Proof depends on

- [Profiles with prescribed or bounded curvature](../surfaces-of-revolution/curvature-models.md)
- [Reading lengths from a pair of parameters](../smooth-embedded-surface-patches/length-in-parameters.md)
- [Principal curvatures near the missing rim of a pseudosphere](pseudosphere-rim-curvatures.md)

## Sources

- F. Paulin, [*Groupes et géométries*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_georiem.pdf), 2026–27, exercise E.65, p. 356, and solution sketch p. 362.
- A. Petrunin and S. Zamora Barrera, [*What is differential geometry?*, v7](https://arxiv.org/pdf/2012.11814v7), exercise 11.7(c), pp. 100–101 (tractrix branch); lemma 13.6 and exercise 13.7, p. 111, with hint p. 199 (loss of compactness).

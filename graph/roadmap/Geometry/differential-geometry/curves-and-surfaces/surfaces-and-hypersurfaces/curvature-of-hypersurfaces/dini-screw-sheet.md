# Curvature and the helical rim of a Dini sheet

Give a tractrix profile a vertical displacement as it turns about the vertical axis. The result has constant negative Gaussian curvature, yet its two principal bends vary along the profile. The screw pitch also separates successive turns that project to the same point of the horizontal plane.

## Expansion

Let $X$ be the Dini parametrization with $a>0$, write $C=\sqrt{1+a^2}$, and set $e_r=(\cos u,\sin u,0)$, $e_\theta=(-\sin u,\cos u,0)$, and $e_z=(0,0,1)$.

- Verify that increasing $u$ by $2\pi$ at fixed $v$ adds $2\pi a$ to the height without changing the horizontal projection. Deduce that the sheet is not a single height graph over that projection.
- Use injectivity on the half-closed strip and the coordinate differential to show that the open-strip map is a smooth embedding, proper into the complement of the vertical axis and the rim $L(\mathbb R)$, where $L(u)=e_r+au e_z$. In particular, verify avoidance of the deleted sets, rank two, and compactness of preimages of compact sets in that complement.
- Compute the induced metric in the basis $X_u,X_v$: $E=a^2+\sin^2v$, $F=a\cos v\cot v$, and $G=\cot^2v$. Verify that the area density is $C\cos v$.
- Compute the unit normal in the direction of $X_u\times X_v$ as $N=(\cos v\,e_r+a e_\theta-\sin v\,e_z)/C$. With $S=-dN$, verify that the second-form coefficients in parameter order are $(b_{uu},b_{uv},b_{vv})=(-\sin v\cos v,a\cos v,\cot v)/C$, and that $k_1=-\cot v/C$ and $k_2=\tan v/C$.
- Deduce the Gaussian curvature $K=-1/C^2$ and the oriented mean curvature $H=(\tan v-\cot v)/(2C)$.
- At a fixed base point with parameter $v$, show that the signed offset $X+tN$ is a regular local patch after shrinking the neighborhood whenever $|t|<\min\{C\tan v,C\cot v\}$. Identify the signed focal distances as $1/k_1=-C\tan v$ and $1/k_2=C\cot v$.
- Show that height is a submersion on the open sheet and that its gradient for the induced metric is incomplete.

## Depends on


- [Recovering shape from the metric and second form](metric-recovery.md)
- [Curvature of regular parallel sheets](parallel-sheets.md)
- [Riemannian gradient](../../../differentiable-manifolds/riemannian-geometry/riemannian-gradient-and-hessian/riemannian-gradient.md)
- [The Dini screw parametrization](dini-parametrization.md)

## Proof depends on

- [The Dini rim is a closed embedded curve](dini-closed-rim.md)
- [The Dini parametrization is injective up to the rim](dini-parametrization-injective.md)
- [The coordinate differential of the Dini parametrization](dini-coordinate-differential.md)

## Sources

- F. Paulin, [*Introduction topologique à la géométrie*, 2025–26, 2025 final, Exercise III](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf#page=379), pp. 379–380, and [worked calculations](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf#page=434), pp. 434–440 (the solutions of §9.2.5, which ends on p. 440): interior embedding, forms and area, height gradient and principal values; local regular offsets for $|t|<\min\{C\tan v,C\cot v\}$ (Exercise III (7) and its solution) and the focal distances $1/k_i$ (solution of (6)). Part (2e) asks for smoothness with boundary after adjoining the rim; the worked solution does not answer it.

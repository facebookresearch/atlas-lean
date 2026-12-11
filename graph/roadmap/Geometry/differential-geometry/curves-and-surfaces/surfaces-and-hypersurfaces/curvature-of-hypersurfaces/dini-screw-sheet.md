# Curvature and the helical rim of a Dini sheet

Give a tractrix profile a vertical displacement as it turns about the vertical axis. The result has constant negative Gaussian curvature, yet its two principal bends vary along the profile. The screw pitch also separates successive turns that project to the same point of the horizontal plane.

## Expansion

- Fix $a>0$, $C=\sqrt{1+a^2}$, and write $e_r=(\cos u,\sin u,0)$, $e_\theta=(-\sin u,\cos u,0)$, $e_z=(0,0,1)$. Set $h(v)=\cos v+\log\tan(v/2)$. The Dini sheet is the image of $X(u,v)=\sin v\,e_r+(au+h(v))e_z$ for $u\in\mathbb R$, $0<v<\pi/2$. Show that one full turn changes height by $2\pi a$, so that the sheet is not a single height graph over its horizontal projection.
- Show that $X$ is a smooth embedding of the open parameter strip, proper into the complement of the axis and the rim helix $L(u)=e_r+au e_z$.
- Show that in the basis $X_u,X_v$ the metric coefficients are $E=a^2+\sin^2v$, $F=a\cos v\cot v$, $G=\cot^2v$, and that the area density is $C\cos v$.
- Show that the normal $N$ in the direction $X_u\times X_v$ is $(\cos v\,e_r+a e_\theta-\sin v\,e_z)/C$, that with $S=-dN$ the second-form coefficients in parameter order are $(b_{uu},b_{uv},b_{vv})=(-\sin v\cos v,a\cos v,\cot v)/C$, and that the principal curvatures are $k_1=-\cot v/C$ and $k_2=\tan v/C$.
- Show that $K=-1/C^2$ and $H=(\tan v-\cot v)/(2C)$.
- Show that at a fixed base point the offset by a signed distance $t$ with $|t|<\min\{C\tan v,C\cot v\}$ is a regular local patch after shrinking the neighbourhood, with focal distances $1/k_1=-C\tan v$ and $1/k_2=C\cot v$.
- Show that height is a submersion on the interior and that its metric gradient field on the open surface is incomplete.

## Depends on

- [Recovering shape from the metric and second form](metric-recovery.md)
- [Curvature of regular parallel sheets](parallel-sheets.md)
- [Riemannian gradient](../../../differentiable-manifolds/riemannian-geometry/riemannian-gradient-and-hessian/riemannian-gradient.md)

## Sources

- F. Paulin, [*Introduction topologique à la géométrie*, 2025–26, 2025 final, Exercise III](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf#page=379), pp. 379–380, and [worked calculations](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf#page=434), pp. 434–440 (the solutions of §9.2.5, which ends on p. 440): interior embedding, forms and area, height gradient and principal values; local regular offsets for $|t|<\min\{C\tan v,C\cot v\}$ (Exercise III (7) and its solution) and the focal distances $1/k_i$ (solution of (6)). Part (2e) asks for smoothness with boundary after adjoining the rim; the worked solution does not answer it.

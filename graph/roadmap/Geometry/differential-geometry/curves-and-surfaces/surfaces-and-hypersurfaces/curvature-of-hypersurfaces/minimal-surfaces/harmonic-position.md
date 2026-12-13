# Harmonic position in conformal parameters

Take a smooth immersion $X:U\to\mathbb R^3$ from a planar domain with coordinates $(u,v)$. Harmonicity here means vanishing of the ordinary parameter Laplacian $\Delta_0=\partial_u^2+\partial_v^2$, applied separately to the three Cartesian coordinates of $X$. It tests minimality when the given coordinates are conformal; it is not a test in arbitrary parameters.

## Expansion

- Write $E=|X_u|^2$, $F=\langle X_u,X_v\rangle$, $G=|X_v|^2$. The differential scales all squared lengths at the point by one positive factor precisely when $F=0$ and $E=G>0$; the induced area density is then $E$.
- In these coordinates $\Delta_0 X$ is normal. For instance its component against $X_u$ is $\tfrac12\partial_u(E-G)+\partial_v F$, and its component against $X_v$ is $\tfrac12\partial_v(G-E)+\partial_u F$.
- For $N=(X_u\times X_v)/E$, the normal component of the Laplacian is $b_{uu}+b_{vv}=2EH$, with $b_{ij}=\langle X_{ij},N\rangle$ and $H$ the averaged signed curvature. Hence $\Delta_0 X=2EHN$ along the parametrisation, even if its image has several sheets.
- A regular conformal patch has $H\equiv0$ if and only if all three position coordinates are harmonic. Regularity supplies the positive scale in the reverse implication; three harmonic functions without the conformality and rank conditions do not constitute this criterion.

## Depends on

- [Mean curvature and its normal vector](area-variation.md)
- [Metric evaluated on coordinate vectors](../../../../differentiable-manifolds/riemannian-geometry/spaces-of-riemannian-metrics/metric-in-coordinates-apply.md)

## Sources

- Frédéric Paulin, [*Introduction topologique à la géométrie*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf), M1, 2025–26, 2022 final, III(1–2), pp. 369–370; solution, pp. 397–398. The coordinate calculation is local on each immersed sheet.

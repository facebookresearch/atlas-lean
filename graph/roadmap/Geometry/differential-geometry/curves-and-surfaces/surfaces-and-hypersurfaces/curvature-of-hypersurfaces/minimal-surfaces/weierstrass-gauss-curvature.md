# Gauss curvature of Weierstrass data

Let $f,g:B(0,1)\to\mathbb C$ be [holomorphic](../../../../../../Analysis/complex-analysis/cauchy-theory/cauchy-riemann-equations/holomorphic-function.md) on the unit disc $B(0,1)\subset\mathbb C$, with $f$ nowhere zero, and set $P=\tfrac12 f(1-g^2,\ i(1+g^2),\ 2g)$. For $j\in\{1,2,3\}$, let $H_j$ be the holomorphic function on $B(0,1)$ satisfying $H_j'=P_j$ and $H_j(0)=0$. Set $X=(\operatorname{Re}H_1,\operatorname{Re}H_2,\operatorname{Re}H_3)$ and write $z=u+iv$. Put $q=fg'$ and $E=|f|^2(1+|g|^2)^2/4$, where $g'$ is the complex derivative of $g$. On each sufficiently small embedded sheet, the Gauss curvature $K$ satisfies
$$
K=-\frac{|q|^2}{E^2}=-\frac{16|g'|^2}{|f|^2(1+|g|^2)^4}.
$$

## Expansion

- Prove that, with $q=fg'$ and the normal $N$ of the immersion, the normal coefficient $b_{uv}=\langle X_{uv},N\rangle$ equals $\operatorname{Im}q$ (not covered in Paulin, 2025–26, solution of the 2022 final, III(3d), pp. 398–401).
- Prove that, with $q=fg'$ and the normal $N$ of the immersion, the normal coefficient $b_{vv}=\langle X_{vv},N\rangle$ equals $\operatorname{Re}q$ (not covered in Paulin, 2025–26, solution of the 2022 final, III(3d), pp. 398–401).

## Depends on

- [Holomorphic function](../../../../../../Analysis/complex-analysis/cauchy-theory/cauchy-riemann-equations/holomorphic-function.md)

## Proof depends on

- [Conformal metric of Weierstrass data](weierstrass-metric.md)
- [Oriented normal of Weierstrass data](weierstrass-normal.md)
- [Injectivity of the differential and the local immersion form](../../../../differentiable-manifolds/differential-topology/immersions/immersion-at-of-injective-mfderiv.md)

## Sources

Frédéric Paulin, Introduction topologique à la géométrie, M1 course notes, 2025–26, [course notes](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf): solution of the 2022 final, III(3b–d), pp. 398–401.

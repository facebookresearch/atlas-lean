# Outward-first orientation of the boundary

Let $M$ be an oriented smooth real $n$-manifold with smooth boundary, $n\geq1$. At $p\in\partial M$ assign to an ordered basis $(w_1,\ldots,w_{n-1})$ of $T_p\partial M$ the sign of $(v,w_1,\ldots,w_{n-1})$ in $T_pM$, where $v$ is **any** outward transverse vector. In a chart with inward coordinate $t\geq0$, outward means $dt_p(v)<0$. This prescription defines the induced orientation on $\partial M$; it needs no choice of metric. For $n=1$ it assigns a sign to the boundary point by evaluating the sign of $v$ alone.

## Why it is well defined

A change of boundary coordinates preserves the inward half-line in the quotient $T_pM/T_p\partial M$, hence also the outward half-line. Two outward vectors differ, modulo the boundary tangent space, by a positive scalar: $v'=a v+w$ with $a>0$ and $w\in T_p\partial M$. In the augmented frame the tangential summand adds no determinant and the factor $a$ does not change its sign. Local transverse fields in boundary charts give locally consistent orientations, which consequently agree on overlaps.

For $H^n=\{x_n\geq0\}$ oriented by $(e_1,\ldots,e_n)$, use $v=-e_n$. Moving this vector from first to last place takes $n-1$ transpositions, and its minus sign contributes one more sign change. Thus the boundary sign relative to $(e_1,\ldots,e_{n-1})$ is $(-1)^n$. This coordinate sign is not independent of **which coordinate** is normal: for $\{x_1\geq0\}$ the frame $(-e_1,e_2,\ldots,e_n)$ has sign $-1$ in every dimension. The convention in both cases is outward first.

## Sources

- R. Sjamaar, [*Manifolds and Differential Forms*](https://pi.math.cornell.edu/~sjamaar/manifolds/manifold.pdf), revised 2017, §9.1, including Example 9.6 for the last-coordinate half-space.
- L. Sadun, [*Notes on Differential Forms*](https://arxiv.org/abs/1604.07862v1), chapter 2, §1, p. 13.
- [Tau Ceti differential-geometry roadmap, §5.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/8cc2f79f60ebc394160c214a3d0abd16c3c0aff9/TauCetiRoadmap/DifferentialGeometry/README.md#L1648-L1672), for the outward-first characterization, its first-coordinate model and the signs of interval endpoints.

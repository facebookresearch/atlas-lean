# Positive intensity of points in infinite Poisson clusters

Let $r>0$. For $s>0$ take a homogeneous Poisson point process $Y$ of
intensity $s$ per unit area on $\mathbb R^2$. Join distinct points whose
Euclidean distance is at most $2r$. Put

$$
\theta_r(s)=\mathbb E\,\#\{x\in Y\cap[0,1)^2:
   x\text{ belongs to an infinite connected component}\}.
$$

There is a finite $s_0(r)>0$ such that $\theta_r(s)>0$ for all $s>s_0(r)$.

## Depends on

- [Poisson random measure with σ-finite intensity](../../../Probability/infinite-divisibility-regular-variation/levy-processes-and-functional-limits/poisson-random-measure-with-sigma-finite-intensity.md): point counts on the plane.

## Proof depends on

- [Square-grid site percolation](square-grid-site-percolation.md): infinite occupied components for retention probability near one.
- [Independent Poisson counts](../../../Probability/point-processes/poisson-point-processes/map-apply-pi.md): occupation of disjoint cells in finite windows.

## Sources

- H.-O. Georgii, [*Phase transition and percolation in Gibbsian particle models*](https://arxiv.org/pdf/math/9910005v1), survey (1999), §3, pp. 11–12, Boolean model, (12) and Theorem 3.1.
- D. Dereudre, [*Introduction to the theory of Gibbs point processes*](https://arxiv.org/pdf/1701.08105v2), mini-course (2018), §2.7, p. 27, Proposition 13 and scaling; §2.8, p. 33, (34) (unit-box intensity).

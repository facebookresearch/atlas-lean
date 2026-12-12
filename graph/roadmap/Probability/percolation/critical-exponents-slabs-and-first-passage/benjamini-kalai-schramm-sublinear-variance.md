# Benjamini-Kalai-Schramm sublinear variance for first-passage percolation

Passage times in first-passage percolation with two-valued weights have variance of order at most distance divided by its logarithm.

**Theorem (Benjamini–Kalai–Schramm).** Let $d\ge2$ and $0<a<b$, and assign i.i.d. passage times $(t_e)$ to the nearest-neighbour edges of $\mathbb Z^d$ with $\Pr(t_e=a)=\Pr(t_e=b)=\tfrac12$. Let $T(0,v)$ be the first-passage time from $0$ to $v\in\mathbb Z^d$. Then there is a constant $C=C(a,b,d)$ such that

$$\operatorname{Var}T(0,v)\le C\,\frac{|v|}{\log|v|}\qquad\text{for all }v\in\mathbb Z^d\text{ with }|v|\ge2 .$$

## Expansion

Average the passage time over random shifts of the start and end points within a box of side |v|^{1/4}, which changes it by a negligible amount but spreads out the influence of individual edges. Apply Talagrand's L^1-L^2 variance inequality for real functions of independent two-valued variables, Var f <= C sum over e of ||Delta_e f||_2^2 / (1 + log(||Delta_e f||_2 / ||Delta_e f||_1)), a consequence of hypercontractivity. Bound the sum of the squared influences by the expected length of geodesics, which is linear in |v|, and show that each L^1 influence is at most a negative power of |v| thanks to the averaging.

## Depends on

- [Planar first-passage metric and time constant](../planar-first-passage/planar-passage-time-and-time-constant.md)

## Proof depends on

- [Influence of an edge on an event](../phase-transition/sharp-thresholds-from-influences/influence.md)
- [Hypercontractivity Theorem (Bonami–Beckner)](../../concentration-inequalities/bonami-beckner-hypercontractivity/hypercontractivity-theorem.md)

## Sources

- I. Benjamini, G. Kalai and O. Schramm, First passage percolation has sublinear distance variance, Annals of Probability 31 (2003), 1970-1978, <https://doi.org/10.1214/aop/1068646373>.

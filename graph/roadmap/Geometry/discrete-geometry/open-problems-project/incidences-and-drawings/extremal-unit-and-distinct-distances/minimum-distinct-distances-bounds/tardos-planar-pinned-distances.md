# Tardos's planar pinned distinct-distances bound

Fix $\varepsilon>0$ and let $e$ be the base of the natural logarithm. There
are $c_\varepsilon>0$ and an integer $n_\varepsilon\ge 2$ such that for every
set $A$ of $n\ge n_\varepsilon$ distinct points in the Euclidean plane, some
$v\in A$ satisfies

$$
\#\{\lVert v-w\rVert_2:w\in A\setminus\{v\}\}
\ \ge\ c_\varepsilon n^{4e/(5e-1)-\varepsilon}.
$$

There is no general-position assumption. Only distances from the one chosen
point are counted, and zero is excluded.

## Depends on

- [Number of distinct distances from a point](../../../../part-01/distinct-and-unit-distances/distinct-distances-from.md).

## Expansion

In §4, Tardos derives Corollary 15 from Corollaries 2 and 14. To expand the
proof prerequisites, separate Corollary 2, the lower bound for distinct
within-row sums, from Theorem 13 and Corollary 14, which turn a sum bound
into a pinned distance bound. The geometric step adapts the proof of
Solymosi–Tóth; Tardos gives the changes in the proof sketch of Theorem 13.

Derived here, not stated by the cited sources: since $4e/(5e-1)>0.8635$,
choose a fixed positive $\varepsilon<4e/(5e-1)-0.8635$ to get the pinned
exponent needed in the three-dimensional application. The paper of
Solymosi–Vu uses $0.8635$ for the all-pairs count. The pinned estimate
also implies that input, since every distance from the pin occurs among
all pairs.

## Remarks

The [Guth–Katz bound](planar-distinct-distances-lower-bound.md) concerns all
pairs of points, not the number of distances from one point.

## Sources

- G. Tardos, [*On distinct sums and distinct distances*](https://doi.org/10.1016/S0001-8708(03)00004-5), *Advances in Mathematics* 180 (2003), 275–289; in the [author's copy](https://www.renyi.hu/~tardos/distinctsums.pdf), §4, Corollary 15 (statement), and Theorem 13 and Corollary 14; §1, Corollary 2.
- J. Solymosi and V. H. Vu, [*Near optimal bounds for the Erdős distinct distances problem in high dimensions*](https://doi.org/10.1007/s00493-008-2099-1), *Combinatorica* 28 (2008), 113–125, p. 114, paragraph after Theorem 1.2.

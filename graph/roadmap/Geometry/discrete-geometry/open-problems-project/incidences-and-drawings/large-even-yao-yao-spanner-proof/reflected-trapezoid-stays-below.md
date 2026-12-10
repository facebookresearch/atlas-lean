# A reflected curved trapezoid stays below the baseline outside the original one

Let $o=(0,0)$, $p=(1,0)$, $\pi/4\leq\theta<\pi/3$, and $H_- = \{(x,y):y\leq0\}$. Let $u,v\in H_-$ be distinct, write $r=\|u-v\|$, and let $\varphi(uv)$ be the polar angle of the directed segment from $u$ to $v$ measured from the positive horizontal axis. Suppose that $0<x_u<1$, $|\varphi(uv)-\pi|<\pi/6$, and $\|o-u\|,\|p-v\|\in[r,1)$.

Reflect $T_\theta$ in the horizontal axis, rotate it through $\varphi(uv)$, dilate by $r$, and translate by $u$ to obtain $T'$. Then $T'\setminus T_\theta\subseteq H_-$. In particular, if $T_\theta$ contains no site above the baseline, the transformed copy cannot contain a site above it either.

## Depends on

- [Curved trapezoid and its critical arc](curved-trapezoid.md), including the open-region convention and the action of similarities.
- Euclidean distance, half-planes, and directed polar angles.

## Proof depends on

- The intersections of the transformed circular arcs with the baseline and the half-planes of their perpendicular bisectors, as in Figure 2. This controls both unit-disk inequalities at a point of $T'$ above the baseline.
- The bound on height above the baseline from the distance to the baseline of the transformed trapezoid. The bound retains the factor $r<1$, so the height is strictly less than $\sin\theta$.

## Sources

- J. Li and W. Zhan, [*Almost All Even Yao-Yao Graphs Are Spanners*](https://doi.org/10.4230/LIPIcs.ESA.2016.62), ESA 2016, §2, Lemma 6 and Figure 2, pp. 62:5–62:6.

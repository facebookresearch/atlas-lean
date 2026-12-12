# Bounds for a retained sender below the baseline

Let $k\geq42$ be an integer and $P$ a finite set of distinct planar sites. Use $2k$ sectors of width $\delta=\pi/k$ measured counterclockwise from the same positive horizontal axis at each site, including the starting ray but not the ending ray. Assume that no direction between distinct sites is a multiple of $\delta$. Set $\theta=\lceil k/4\rceil\delta$ and take the normalized curved trapezoid $T_\theta$ with baseline endpoints $u=(0,0)$ and $p=(1,0)$.

Suppose $u,v,w\in P$ are distinct, $v$ is on the critical arc of $T_\theta$, and $u,w$ are in the same sector at $v$, with $\|v-w\|\leq\|v-u\|=1$ and $y_w\leq0$. Let $(x_w,y_w)$ be the coordinates of $w$, and let $\varphi(wp)$ denote the polar angle of the vector from $w$ to $p$. Then $0<x_w<1$, $0<\varphi(wp)\leq\delta$, and

$$
|y_w|\leq (1-x_w)\tan\delta,
\qquad
\|v-w\|\leq (1-x_w)\sec(\theta+\delta).
$$

These are bounds on the geometric configuration; the statement does not require either arc to be selected by a graph construction.

## Depends on

- [Curved trapezoid and its critical arc](curved-trapezoid.md), for the normalized baseline and critical arc.
- [Directed Yao graphs on planar points](../directed-yao-graph.md), for the grid of sectors at the receiving site.

## Proof depends on

- Comparison of inscribed angles: on one side of the line through a chord, a point sees the chord at a smaller angle than a point on the circle on that side exactly when it lies outside the circle.

## Expansion

Derived here, not stated by the cited sources: Put $\alpha=\varphi(uv)$, $\eta=\varphi(wv)$ and $s=\|v-w\|$. Since $\pi$ is a grid multiple, $\alpha$ and $\eta$ are in the same open grid sector inside $(0,\theta)$ after reversing the directions at $v$. Write $w=(\cos\alpha-s\cos\eta,\sin\alpha-s\sin\eta)$. Grid avoidance gives $y_w<0$, so $s\sin\eta>\sin\alpha$ and $\eta>\alpha$. It follows that $0<x_w<\cos\alpha<1$.

If $\alpha<\delta$, the two directions lie in the first sector, so the direction from $w$ to $p$ is at most $\eta<\delta$: $p$ is farther right and lower than $v$, while both lie to the right of $w$ and above it. If $\alpha>\delta$, write $\beta=\angle uvw=\eta-\alpha<\delta$. The isosceles triangle $upv$ gives $\angle upv=(\pi-\alpha)/2<(\pi-\delta)/2$. In triangle $uvw$, $\|u-v\|\geq\|w-v\|$ gives $\angle uwv\geq(\pi-\beta)/2$. The points $p$ and $w$ lie on the same side of line $uv$, so the smaller angle at $p$ puts $p$ outside the circumcircle of $uvw$. The points $p$ and $v$ are also on the same side of line $uw$, so $\varphi(wp)=\angle upw\leq\angle uvw=\beta$. Grid avoidance rules out $\alpha=\delta$.

Use $|y_w|=(1-x_w)\tan\varphi(wp)$ and $\|v-w\|=(x_v-x_w)\sec\eta$ with $x_v\leq1$ and $\eta<\theta+\delta$ to obtain the displayed inequalities.

## Sources

- J. Li and W. Zhan, [*Almost All Even Yao-Yao Graphs Are Spanners*](https://doi.org/10.4230/LIPIcs.ESA.2016.62), ESA 2016, §4, proof of Lemma 12, case 2 and Figure 6, pp. 62:10–62:11; §2, Definition 5, pp. 62:5–62:6, for the normalized critical arc. The sector convention is in §§1–2, pp. 62:1–62:4. Case 2 on p. 62:11 is printed for arbitrary site sets and gives $0\leq\varphi(wp)\leq\pi/k$. This page states the special case of sites that avoid the grid rays; $y_w<0$ gives the strict lower bound, as derived here.

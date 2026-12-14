# A short trapezoidal path below an empty curved trapezoid

Let $k\geq42$, and let a finite set of distinct planar sites $P$ avoid the grid rays for $2k$ sectors, with compatible priorities for outgoing and contact ties. Let $\theta=\lceil k/4\rceil\pi/k$ be the shape parameter of $TY_{2k}$. Take the normalized $T_\theta$ with $o=(0,0)$ and $p=(1,0)$ and suppose $o\in P$ and $P\cap T_\theta=\varnothing$. Let $a=(x_a,y_a)\in P$ satisfy $0<x_a<1$, $y_a\leq0$, and $0<\varphi(ap)<\pi/6$, where $\varphi(ap)$ is the polar angle from $a$ toward $p$.

In the undirected graph underlying $TY_{2k}(P)$, there is a path from $a$ to $o$ with every edge of length **at most** $\|o-a\|$ and with total length at most

$$
x_a+(2\tau_{2k}+1)|y_a|,\qquad
\tau_{2k}=\bigl(1-2\sin(\pi/(2k)+\pi/8)\bigr)^{-1}.
$$

The upper bound on each edge is a property of the constructed path; the total-length estimate alone does not supply it.

## Depends on

- [Trapezoidal Yao graphs](trapezoidal-yao-graph.md), with the parameter, grid-ray condition, and contact selection at $2k$ sectors.
- [Curved trapezoid and its critical arc](curved-trapezoid.md), with the normalized endpoints and the open-region convention.

## Proof depends on

- [A reflected curved trapezoid stays below the baseline outside the original one](reflected-trapezoid-stays-below.md), for the disk and baseline comparison used below.
- [Stretch bound for the overlapping Yao graph](overlapping-yao-spanners.md) and [its transfer to the trapezoidal graph away from grid rays](trapezoidal-yao-spanners.md). The overlapping proof constructs a path whose first edge has length at most the pair distance and whose recursive pair is strictly closer. The whole path has no edge longer than the original pair distance.

## Sources

- J. Li and W. Zhan, [*Almost All Even Yao-Yao Graphs Are Spanners*](https://doi.org/10.4230/LIPIcs.ESA.2016.62), ESA 2016, §4, Lemma 11 and Figure 5, pp. 62:8–62:10. This page states a special case of Lemma 11 (site sets that avoid the grid rays, $k\geq42$). Lemma 11 prints that each edge is shorter than $\|oa\|$; that strict bound fails when the constructed path is the single edge from $a$ to $o$, so the page states the non-strict bound.

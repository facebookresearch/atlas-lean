# Trapezoidal Yao graphs

Fix an integer $k>24$, a finite set of distinct planar sites $P$, a common positive horizontal polar axis, and $\theta=\lceil k/8\rceil\,2\pi/k$. In this range $\pi/4\leq\theta<\pi/3$. At each $u\in P$ and each $j=0,\ldots,k-1$, use two copies of $T_\theta$: the original and its reflection in the horizontal axis, both rotated through $2j\pi/k$ and placed with their attached point at $u$.

For each copy, dilate its closure about $u$ from scale zero until it first meets another site. If no positive dilation makes contact, add nothing. If several sites are met at the first scale, choose the first among them in a fixed priority order of the other sites at $u$. The chosen contact selects an arc from $u$ to the site only if it lies on the critical arc of the dilated copy; otherwise add nothing. There is at most one arc per copy. The selected arcs form the **trapezoidal Yao graph** $TY_k(P)$. Distances use its undirected edges with Euclidean weights.

Say that sites avoid the grid rays if, for each ordered pair of distinct sites, the direction from the first to the second is not a multiple of $2\pi/k$. The comparison results use such site sets and use the same site priority at $u$ for outgoing choices in the Yao variants. This condition excludes contacts on the rays through the two ends of a critical arc; it does not require all distances to be different.

## Depends on

- [Curved trapezoid and its critical arc](curved-trapezoid.md), including the reflected and rotated copies and the use of the boundary at first contact.
- [Directed Yao graphs on planar points](../directed-yao-graph.md), for the angular grid and directed arcs on a finite planar site set.

## Sources

- J. Li and W. Zhan, [*Almost All Even Yao-Yao Graphs Are Spanners*](https://doi.org/10.4230/LIPIcs.ESA.2016.62), ESA 2016, §3, Definition 9, p. 62:7. The first part of Lemma 10 checks the range of $\theta$; §1, p. 62:2, specifies consistent tie resolution for outgoing Yao choices.

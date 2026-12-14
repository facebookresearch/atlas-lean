# Yao–Yao spanner cone counts

The number of cones $k$ decides whether incoming-edge pruning preserves uniformly short paths, that is, whether one stretch bound serves $YY_k(P)$ for every finite planar set $P$ ([The Open Problems Project, problem 70](https://topp.openproblem.net/p70)). Each page states its sector convention. Bauer and Damian's proof uses the six-cone Theta graph to obtain bounds for Yao–Yao graphs with $6m$ cones for $m\ge 6$. This gives positive examples below the threshold of the separate theorem for all sufficiently large even counts.

- [Which even Yao–Yao cone counts from 8 to 28, or from 32 to 82 and not divisible by six, admit a uniform stretch bound?](even-counts-8-to-82-stretch-question.md)
- [Six-cone Yao–Yao graphs have no uniform stretch bound, even in convex position](six-cone-yao-yao-nonspanner.md)
- [Yao–Yao spanners with a multiple of six cones](multiple-of-six-yao-yao-spanners.md)

By cone count $k$:

- Odd $k\ge3$: no uniform bound, by the [odd-count counterexamples](../odd-yao-yao-nonspanner-proof/odd-cone-counts-have-unbounded-yao-yao-stretch.md), whose sectors contain their ending ray.
- $2\le k\le5$: Damian, Iacono and Winslow ([*Spanning Properties of Theta–Theta-6*](https://doi.org/10.1007/s00373-020-02135-2), Graphs and Combinatorics 36 (2020), §6) write that previous results show that $YY_k$ is not a spanner for $k\le5$ (their $k$ is at least $2$). Their introduction credits $k=4$ to Damian, Molla and Pinciu (EuroCG 2009) and $k=5$ to Barba et al. (Journal of Computational Geometry, 2015).
- $k=6$: no uniform bound, even for points in convex position ([six cones](six-cone-yao-yao-nonspanner.md)).
- $k=30$: the same paper's introduction credits M. Damian (*Cone-based spanners of constant degree*, Computational Geometry 68 (2018), 48–61) with a spanning ratio of $16.76$ for $YY_{30}$.
- $k=6m$ with $m\ge6$: a uniform bound ([multiples of six](multiple-of-six-yao-yao-spanners.md)).
- Even $k\ge84$: a uniform bound, by the [theorem for all even counts from 84 onward](../large-even-yao-yao-spanner-proof/large-even-yao-yao-spanner-theorem.md).
- The other even counts make up the [question above](even-counts-8-to-82-stretch-question.md).

See also the [short Yao–Yao paths for six-cone Theta edges](../six-cone-theta-edge-replacement-proof/short-yao-yao-paths-for-six-cone-theta-edges.md).

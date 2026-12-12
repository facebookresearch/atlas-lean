# The root-endpoint distance diverges in the recursive odd Yao–Yao graphs

Fix an integer $k\geq 3$, put $\theta=2\pi/(2k+1)$, and fix an integer $d_0>\lceil 6/(1-\cos(\theta/2))\rceil$. For each integer depth $r\geq 1$, use the Jin–Li–Zhan set $P_r$ of normal and auxiliary points. Start at the same ordered horizontal segment with endpoints $\mu_1,\mu_2$ at distance one, subdivided into $d_0$ equal nonempty pieces. Generate the other points by the projection, refinement, and leaf rules in §3 and the auxiliary-point placement of §5. Use the same right-closed angular sectors $(j\theta,(j+1)\theta]$, $0\leq j\leq 2k$, at every site in both passes. The Euclidean-weighted shortest-path distance from $\mu_1$ to $\mu_2$ in the undirected graph after incoming pruning tends to infinity as $r$ grows.

## Depends on

- [Incoming-edge pruning in a Yao–Yao graph](../incoming-pruning-in-a-yao-yao-graph.md), with the right-closed sectors of the construction.
- [Normal hinge-set partition](normal-points-partition-into-hinge-sets.md), for the depth parameter and the normal points used in $P_r$.

## Proof depends on

- [No long-range edge survives between extended hinge sets](extended-hinge-sets-have-no-long-range-edges.md), used to force paths to visit the intervening sets rather than merely to exhibit a long walk.

## Expansion

1. **Ordered transitions.** Establish the first and last sets at the two root endpoints and the intervening order, which is not an ordering by a Cartesian coordinate. SoCG §4 and the paragraph before Lemma 16 describe traversal order and the resulting shortest-path constraint. The explicit traversal is Algorithm 3 of the unrefereed extended version (§4.1, pp. 18–19), including the shared hinge set at the boundary of two neighboring pairs.
2. **Separation for one pair.** At depth $r-1$, distinguish the former and latter extended hinge sets of each internal pair from its middle set. Check the geometric separation of the two outer sets and how much the auxiliary offsets can reduce it. The estimate with factor $1-6/d_0$ is in Lemma 27 of the unrefereed extended version (§6, p. 33), not a separate lemma of SoCG.
3. **Growth of total pair length.** Bound the loss from pieces that do not produce internal children separately from the increase by $1/\cos(\theta/2)$ when a retained piece is replaced by its two equal sides. The level-by-level sum and explicit endpoint estimate appear in the proof of Lemma 28 in the unrefereed extended version (§6, pp. 33–34). Keep the two editions' displayed bounds distinct.

Derived here, not stated by the cited sources: For the summation, index the extended hinge sets by traversal order and use the path's first visit to each index. An edge changes the index by at most one. Thus first visits are ordered even if the path backtracks. Take the subpath from the first visit to each pair's former set to the first visit to its latter set. Once the order of the depth-$r-1$ pair intervals is established, these subpaths share no edge occurrence, even if two intervals share an endpoint set.

## Sources

- Y. Jin, J. Li and W. Zhan, [*Odd Yao-Yao Graphs are Not Spanners*](https://doi.org/10.4230/LIPIcs.SoCG.2018.49), SoCG 2018, §2 (pp. 49:3–49:5), §§3–5 (pp. 49:5–49:13), and Lemma 16 (p. 49:13). This page states the divergence conclusion of that lemma.
- Y. Jin, J. Li and W. Zhan, [extended author version, arXiv:1704.03132v4](https://arxiv.org/abs/1704.03132v4), unrefereed, Algorithm 3 (p. 19) and Lemmas 27–28 (pp. 33–34), for the deferred proof and its estimates.

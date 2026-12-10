# No long-range edge survives between extended hinge sets

Fix integers $k\geq 3$ and $r\geq 1$, and put $\theta=2\pi/(2k+1)$. Fix an integer $d_0>\lceil 6/(1-\cos(\theta/2))\rceil$. Use the depth-$r$ Jin–Li–Zhan construction: partition the horizontal unit root segment into $d_0$ equal pieces and generate the normal points $P_r^{\mathrm n}$ by the depth-first projection and refinement in §3.2. To obtain $P_r$, include the auxiliary points of §5: choose candidate centers in later sibling gadgets using projection along the parent segment, and place the auxiliary points at the prescribed signed angular offsets and depth-first scales, including the small extra offset in the same-hinge-set case of Figure 9(c–d).

Use the hinge-set order of §4, which follows traversal from the first root endpoint to the second. An extended hinge set is a normal hinge set together with the auxiliary points whose nearest normal point belongs to it. Construct $YY_{2k+1}(P_r)$ with common, right-closed sectors $(j\theta,(j+1)\theta]$ at every site, where $j=0,\ldots,2k$, using both arc selections before forgetting orientation. Every edge of this graph has its endpoints in the same extended hinge set or in two consecutive extended hinge sets. The assertion is about this particular placement and order, not about arbitrary auxiliary points near the normal points.

## Depends on

- [Incoming-edge pruning in a Yao–Yao graph](../incoming-pruning-in-a-yao-yao-graph.md), with right-closed sectors at both passes.
- [Normal hinge-set partition](normal-points-partition-into-hinge-sets.md), for the underlying sets and the normal-point construction.

## Proof depends on

- [Odd-cone boundary reversal](odd-cone-boundary-reversal.md), the angular asymmetry used in the analysis of potential edges in §§4–5.

## Expansion

Separate the reduction to sibling subtrees, the restrictions on arcs joining them, and the construction of the competing choices. For the first pass, a closer site must be in the sender's cone. For incoming pruning, a shorter competing arc must already be present after the first pass, and the competing sender must lie in the same cone at the receiver. Account for both orientations and for endpoints that are auxiliary points as well as normal points. SoCG §5, p. 49:13, defers the detailed argument. See Claim 17 (§4.2, p. 19) and Property 24 and Lemmas 25–26 (§5, pp. 28–32) of the unrefereed extended version for the outstanding steps.

## Sources

- Y. Jin, J. Li and W. Zhan, [*Odd Yao-Yao Graphs are Not Spanners*](https://doi.org/10.4230/LIPIcs.SoCG.2018.49), SoCG 2018, Definitions 2–3 (p. 49:2), §§3–4 and Definition 13 (pp. 49:5–49:11), §5, Definition 14 and Lemma 15 (p. 49:12), and Figure 9 and Lemma 16 (p. 49:13).
- Y. Jin, J. Li and W. Zhan, [extended author version, arXiv:1704.03132v4](https://arxiv.org/abs/1704.03132v4), unrefereed, §§4.1–4.2 and §5 (pp. 16–32), for the explicit order and the deferred proof.

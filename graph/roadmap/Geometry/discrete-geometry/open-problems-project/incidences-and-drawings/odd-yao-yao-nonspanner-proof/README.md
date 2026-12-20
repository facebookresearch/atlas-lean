# Proof roadmap for the odd Yao–Yao counterexamples

The [odd-count theorem](odd-cone-counts-have-unbounded-yao-yao-stretch.md) rules out a uniform stretch bound for each fixed odd cone count. It is one part of the [cone-count question](../yao-yao-cone-counts/uniform-stretch-cone-count-question.md), not a classification of the even counts. The construction below follows Jin, Li and Zhan's [extended author version, arXiv:1704.03132v4](https://arxiv.org/abs/1704.03132v4), §§2–6, an unrefereed account of the proof details. The conference result is [SoCG 2018, Theorem 5](https://doi.org/10.4230/LIPIcs.SoCG.2018.49); the author version numbers the overall result Theorem 4.

- [Odd Yao–Yao graphs have no uniform stretch bound](odd-cone-counts-have-unbounded-yao-yao-stretch.md)
- [Three-cone Yao–Yao graphs have no uniform stretch bound](three-cone-yao-yao-stretch.md)
- [Five-cone Yao–Yao graphs have no uniform stretch bound](five-cone-yao-yao-stretch.md)
- [Reversing an odd-cone boundary ray gives an interior ray](odd-cone-boundary-reversal.md)
- [Each normal point belongs to exactly one hinge set](normal-points-partition-into-hinge-sets.md)
- [No long-range edge survives between extended hinge sets](extended-hinge-sets-have-no-long-range-edges.md)
- [The root-endpoint distance diverges in the recursive odd Yao–Yao graphs](recursive-odd-yao-yao-endpoint-distance.md)

## Which cone counts use the recursion?

The proof treats the three- and five-cone cases using prior counterexamples. Its recursive family is for $2k+1\ge 7$. Here $k$ is the fixed cone parameter, and $r$ is the recursion depth (written $m$ in the author version). The two endpoints of the root segment stay at a fixed positive distance as $r$ grows. It is their **shortest-path distance in the pruned graph**, not the length of a chosen route, that must grow. See §2 and the end of §6 of the author version.

## Normal points: build directed boundary pairs

With cone width $\theta=2\pi/(2k+1)$, reversing a boundary ray adds $\pi=(k+\tfrac12)\theta$. The reverse direction is therefore between consecutive boundary rays. This asymmetry is why the argument starts with ordered boundary pairs rather than unoriented segments.

A gadget divides a parent segment into pieces. Over a nonempty piece $\alpha_{i-1}\alpha_i$, the apex $\beta_i$ has equal sides and angle $\angle\alpha_{i-1}\beta_i\alpha_i=\pi-\theta$. The child pairs are $(\beta_i,\alpha_{i-1})$ and $(\alpha_i,\beta_i)$: one starts at the apex and the other ends there. These directions, not the two rays out of the apex, are cone boundaries (Definition 8 and footnote 5 of the author version; see also the proceedings, §3.1, pp. 49:5–49:6).

The tree is built in depth-first order. Projection uses already constructed earlier sibling subtrees, and refinement keeps sibling pair lengths comparable so projection can be repeated. Pieces that would cause self-intersection near shared endpoints are not recursed; different segments can have different sawteeth (§2, Figures 1d–f). See §3, especially Definitions 5 and 7–9, Algorithm 1, Properties 10–12 and 14, and Corollary 13 of the author version.

## Hinge sets: specify the shortcuts to exclude

The normal points are assigned to disjoint hinge sets. The traversal orders these sets; it is not a claim that they follow an increasing Cartesian coordinate. A hinge connection stays within one set or joins consecutive sets. The other connections are the ones the construction must exclude. The classification in §4 uses the order of sibling subtrees and the cones of their points to restrict where such connections can occur. See §4.1 (Lemma 15 and Algorithm 3) and §4.2 (Lemmas 19–20 and Corollary 21) of the author version.

## Auxiliary points: check both selections

The normal-point skeleton alone can have long-range edges. Projection identifies candidate centers in later sibling gadgets, and the auxiliary points are added close to their centers at controlled scales and angles. Extend each hinge set by adjoining the auxiliary points of its normal points. A closer site in the right sender cone can prevent an arc in the [directed Yao pass](../directed-yao-graph.md). For the [incoming pruning pass](../incoming-pruning-in-a-yao-yao-graph.md), the shorter competitor must itself have survived the first pass, and the cone is measured at the receiver. The proof checks both directions and also connections involving auxiliary points, rather than just deleting the original normal-to-normal shortcuts. See §5, especially Lemma 22, Property 24 and Lemmas 25–26 of the author version.

## Stretch: sum lower bounds across the ordered sets

Once edges cannot skip extended hinge sets, every endpoint-to-endpoint path reaches the sets in order of first visit, even if it can backtrack. At depth $r-1$, Algorithm 3 visits each internal pair's former, middle and latter hinge sets in succession. The path portions between first visits to each pair's former and latter sets therefore have disjoint edge occurrences. Lemma 27 bounds each such portion below by $(1-6/d_0)$ times the pair length, where $d_0$ is the fixed root subdivision parameter. The auxiliary offsets are included in that estimate.

In the proof of Lemma 28, the pieces that still generate internal pairs retain at least a fraction $1-6/d_0$ of the parent length. The two equal sides replacing such a piece have total length equal to its length times $1/\cos(\theta/2)$. Set $\rho=(1-6/d_0)/\cos(\theta/2)$. For $d_0$ large enough that $\rho>1$, the two estimates give the lower bound $(1-6/d_0)\rho^{r-1}|\mu_1\mu_2|$ on the endpoint distance in the graph. Thus the stretch lower bound grows with $r$ while the Euclidean denominator $|\mu_1\mu_2|$ does not change. See §6, Lemmas 27–28 of the author version.

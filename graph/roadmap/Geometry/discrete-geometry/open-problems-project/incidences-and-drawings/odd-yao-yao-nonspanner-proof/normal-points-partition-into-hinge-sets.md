# Each normal point belongs to exactly one hinge set

Fix integers $k\geq 3$ and $r\geq 1$, and let $\theta=2\pi/(2k+1)$. Use the normal points $P_r^{\mathrm n}$ of the depth-$r$ Jin–Li–Zhan recursion, with no auxiliary points. Start with an ordered horizontal root segment of length one divided into $d_0$ equal nonempty pieces, for a fixed integer $d_0>\lceil 6/(1-\cos(\theta/2))\rceil$ as in Lemma 16. In each gadget the partition points divide the parent segment into pieces; a nonempty piece has an isosceles apex of angle $\pi-\theta$, giving two ordered boundary pairs. Use the depth-first projection and refinement and the leaf-pair and empty-piece rules of §3.2, not an arbitrary subdivision into sawteeth.

Assign hinge sets by the rules in §4. At a gadget above depth $r-1$, a center is an apex or partition point that is an endpoint of at least one internal pair. Its hinge set consists of the center and, from each internal pair incident to it, the one child-pair closest to it, so two incident internal pairs contribute two child-pairs in total. Treat root endpoints as partition centers. A point that is an endpoint of leaf pairs only is not a center and is assigned separately. At depth $r-1$, take the remaining partition and apex points of each gadget after excluding the sets at its two endpoints. Include the isolated-partition-point case deferred in §4, footnote 9. Every point of $P_r^{\mathrm n}$ belongs to exactly one of these hinge sets.

## Depends on

- [Odd-cone boundary reversal](odd-cone-boundary-reversal.md), for the common cone grid in which the construction orders its boundary pairs.

## Proof depends on

The proof needs the placement and leaf rules of the normal-point gadgets, including which pairs can contribute affiliated points near a center and which points occur in more than one pair.

## Expansion

Separate the normal-point construction from membership in the hinge sets. Account for the affiliated leaf points, internal-pair endpoints, isolated partition points, and the final-depth remainder. The isolated-point merge and the proof of unique membership are in §4.1, Figure 14(c) and Lemma 15 (pp. 16–18) of the unrefereed extended version; the proceedings state the partition result and defer the isolated case.

## Sources

- Y. Jin, J. Li and W. Zhan, [*Odd Yao-Yao Graphs are Not Spanners*](https://doi.org/10.4230/LIPIcs.SoCG.2018.49), SoCG 2018, §2 (p. 49:4) for normalization, §§3.1–3.2 (pp. 49:5–49:9) for the normal points, and §4, Lemma 12 and Figures 6–7 (p. 49:10) for the partition.
- Y. Jin, J. Li and W. Zhan, [extended author version, arXiv:1704.03132v4](https://arxiv.org/abs/1704.03132v4), unrefereed, §4.1, Figure 14(c) and Lemma 15 (pp. 16–18), for the deferred proof details.

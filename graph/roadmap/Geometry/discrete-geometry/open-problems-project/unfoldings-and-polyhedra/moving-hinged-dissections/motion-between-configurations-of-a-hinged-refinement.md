# A hinged refinement whose planar configurations are connected by motion

Every hinged figure with simple oriented polygonal pieces has an open-chain refinement such that any two planar configurations of the refinement are joined by a continuous motion through legal planar configurations. This refinement has at most three times as many pieces as the total number of vertices counted over the pieces of the original figure. Every legal placement of the original figure induces a legal placement of the refinement in the same region. The theorem does not assert a motion of the original, unrefined figure.

## Depends on

- [Pieces and hinges of a hinged figure](../pieces-and-hinges-of-a-hinged-figure.md), and a refining map as in Abbott et al., §2.2.
- [Planar configurations of a hinged figure](../planar-configurations-of-a-hinged-figure.md): there is no overlap of piece interiors and no topological crossing at coincident hinges. Legal boundary contact is allowed.

## Proof depends on

- [Refining a hinged figure into an open chain of obtuse triangles](chain-refinement-into-obtuse-triangles.md), with the acute vertices of each triangle as the base endpoints.
- The strictly slender straightening theorem for open chains (Abbott et al., §4.1, Theorem 11). A strictly slender adornment has its boundary's inward normal rays, apart from the rays at the base endpoints, meeting the relative interior of its base segment. A triangle whose angle opposite the base is strictly obtuse has this property.

Use Theorem 12 to obtain the open chain. Each triangle is a strictly slender adornment along the segment between its acute vertices. Theorem 11 then allows even a self-touching legal configuration to straighten; the strict simplicity assumption of Theorem 10 is not needed in this open-chain case. Straighten the first configuration and reverse the straightening of the second, passing through a common straight placement. All hinges stay fixed as identifications of piece vertices during these motions. The refining map, not the straightening theorem, supplies the configurations corresponding to placements of the original figure.

## Sources

- Abbott et al., [*Hinged Dissections Exist*](https://erikdemaine.org/papers/HingedDissections_DCG/), *Discrete & Computational Geometry* **47** (2012), §2.2, Lemma 2, and §4, Theorems 9, 11 and 12 and the proof of Theorem 9.

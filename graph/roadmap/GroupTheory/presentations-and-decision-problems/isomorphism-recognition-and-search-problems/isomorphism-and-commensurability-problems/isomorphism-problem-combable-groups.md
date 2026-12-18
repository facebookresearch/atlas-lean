# The isomorphism problem is unsolvable for combable groups

There is a recursive sequence of finite presentations of combable groups for which no algorithm decides which of the groups are isomorphic to the first one.

A group $\Gamma$ with finite generating set $A$ is combable if there are words $\sigma_\gamma$ over $A^{\pm 1}$, one for each $\gamma \in \Gamma$ and representing it, and a constant $k > 0$ such that for each $\gamma \in \Gamma$ and $a \in A$ the paths in the Cayley graph from the identity labeled $\sigma_\gamma$ and $\sigma_{\gamma a}$ remain uniformly $k$-close (the fellow traveller property). The isomorphism problem is unsolvable in the class of combable groups (Theorem B of the source): there are a finitely generated free group $F(A)$ and a recursive sequence of finite subsets $R_n \subseteq F(A)$ such that each group $\Gamma_n = \langle A \mid R_n \rangle$ is combable, but there is no algorithm deciding which $\Gamma_n$ are isomorphic to $\Gamma_1$.

The groups constructed are neither bicombable nor automatic; for those classes the problem is left open by the source.

## Depends on

- [Group](../../../group-basics/group.md)
- [Cayley digraph](../../../../GraphTheory/algebraic-graph-theory/part-01/directed-cayley-graph.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on


- [Triviality of finitely presented groups is undecidable](../markov-properties-of-finite-presentations/triviality-of-finite-presentations-undecidable.md)
- [Serre's Property FA](../../../free-groups/automorphisms-of-free-groups/finite-index-subgroups-of-automorphism-groups-of/has-property-fa.md)
- [Fibre-product subgroup associated to a finite presentation](presentation-fibre-product.md)
- [Property Ψ for a finitely presented group](property-psi.md)
- [Double of a group along a subgroup](group-double-along-subgroup.md)
- [Change of free basis for a surjection with half the basis in its kernel](stabilized-nielsen-normalization.md)

## Expansion

The undecidability input is Miller’s fixed-size triviality theorem, cited in the proof of Proposition 1.1: there is a computable sequence of presentations on one fixed finite generating alphabet, with the same number of relators, each presenting either the trivial group or an infinite group, for which triviality is undecidable. The general triviality theorem does not give this form. The rest of Proposition 1.1’s generation reduction requires proving that a trivial quotient gives the entire product $F\times F$, while an infinite quotient gives a fibre-product subgroup that is not finitely presentable. Proposition 1.2 transfers property $\Psi$ to the fundamental group of a compact negatively curved 2-complex by a modified Rips construction.

Theorem 4.1 uses a group $A$ with property FA and a finitely presented group $B$ with property $\Psi$ that contains no copy of $A$. In the double of $(A*B)\times F$ along the graph of each homomorphism $\phi_n:F\to B$, Proposition 2.3 recovers $\ker\phi_n$ intrinsically via centralizers of maximal copies of $A$. The retraction onto $F$ then relates finite normal generation of that kernel in the double to finite presentability of the image. These steps distinguish doubles from the generating and nongenerating cases. When both images are all of $B$, Lemma 2.4 supplies the basis change; the induced automorphism must carry one graph subgroup onto the other and extend to an isomorphism of the doubles. The presentations of the doubles must be produced effectively, and a generating case serves as the fixed comparison group.

The geometric step is Theorem 3.3: a graph double $\Delta(N\times F;\widehat F)$ is combable when $N$ is semihyperbolic and $F$ is combable. This applies to the choices in the proof of Theorem B. Bridson’s examples are neither bicombable nor automatic and do not settle the isomorphism problem in those classes.

## Sources

- M. R. Bridson, "The conjugacy and isomorphism problems for combable groups", Mathematische Annalen 327 (2003), no. 2, 305–314, https://doi.org/10.1007/s00208-003-0453-6; read in arXiv:math/0203109v1 (Theorem B in the introduction and Theorem 4.1 of arXiv:math/0203109v1).

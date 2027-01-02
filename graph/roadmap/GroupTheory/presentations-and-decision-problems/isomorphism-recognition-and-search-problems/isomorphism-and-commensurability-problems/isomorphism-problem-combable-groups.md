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
- [Generators of the fibre product of a finite presentation with itself](../../../extensions-and-cohomology/computability-of-group-homology/fibre-product-of-a-finite-presentation.md)
- [Property Ψ for a finitely presented group](property-psi.md)
- [Double of a group along a subgroup](group-double-along-subgroup.md)
- [Change of free basis for a surjection with half the basis in its kernel](stabilized-nielsen-normalization.md)

## Expansion

The undecidability input is Miller’s fixed-size triviality theorem, cited in the proof of Proposition 1.1: there is a computable sequence of presentations on one fixed finite generating alphabet, with the same number of relators, each presenting either the trivial group or an infinite group, and each with a relator that is not the identity of the free group, so that the quotient map has a nontrivial kernel, for which triviality is undecidable. The general triviality theorem does not give this form. The rest of Proposition 1.1’s generation reduction requires proving that a trivial quotient gives the entire product $F\times F$, while an infinite quotient with nontrivial kernel gives a fibre-product subgroup that is not finitely presentable. The kernel condition is needed: with two letters and no relators the quotient is infinite, but the fibre product is the diagonal free group. Proposition 1.2 transfers property $\Psi$ to the fundamental group of a compact negatively curved 2-complex by a modified Rips construction.

Theorem 4.1 uses a group $A$ with property FA and a finitely presented group $B$ with property $\Psi$ that contains no copy of $A$. Property $\Psi$ supplies the homomorphisms. Fix a finite generating set $X$ of $B$ and an integer $m\ge|X|$ that is large enough for property $\Psi$ with respect to $X$. Let $(S_n)_{n\ge1}$ be the sequence of sets of $m$ words that it gives, each in the order in which the algorithm lists its words. Let $F$ be the free group with basis $\sigma_1,\ldots,\sigma_m,\tau_1,\ldots,\tau_m$, and let $\phi_n:F\to B$ send $\sigma_k$ to the value in $B$ of the $k$-th word of $S_n$ and $\tau_k$ to $1$, for $1\le k\le m$. So the image of $\phi_n$ is $B$ or is not finitely presentable, and no algorithm decides which. The doubles are formed with these homomorphisms only. In the double of $(A*B)\times F$ along the graph $\{(\phi_n(w),w):w\in F\}$ of each $\phi_n$, Proposition 2.3 recovers $\ker\phi_n$ intrinsically via centralizers of maximal copies of $A$. The retraction onto $F$ then relates finite normal generation of that kernel in the double to finite presentability of the image. These steps distinguish doubles from the generating and nongenerating cases.

When $\phi_i$ and $\phi_j$ are both onto $B$, the two doubles are isomorphic. Lemma 2.4, the [change of free basis](stabilized-nielsen-normalization.md), applied to $\phi_i$ and the generators $\phi_j(\sigma_1),\ldots,\phi_j(\sigma_m)$ of $B$, gives an automorphism $\Phi$ of $F$ with $\phi_i(\Phi(\sigma_k))=1$ and $\phi_i(\Phi(\tau_k))=\phi_j(\sigma_k)$ for every $k$. Let $\iota$ be the automorphism of $F$ that exchanges $\sigma_k$ and $\tau_k$ for every $k$. Then $\phi_i\circ\Phi\circ\iota=\phi_j$, because both sides send $\sigma_k$ to $\phi_j(\sigma_k)$ and $\tau_k$ to $1$. Hence the automorphism $\mathrm{id}_{A*B}\times(\Phi\circ\iota)$ of $(A*B)\times F$ carries the graph of $\phi_j$ onto the graph of $\phi_i$, and it induces an isomorphism of the doubles. The presentations of the doubles must be produced effectively, and a generating case serves as the fixed comparison group.

The geometric step is Theorem 3.3: a graph double $\Delta(N\times F;\widehat F)$ is combable when $N$ is semihyperbolic and $F$ is combable. This applies to the choices in the proof of Theorem B. Bridson’s examples are neither bicombable nor automatic and do not settle the isomorphism problem in those classes.

## Sources

- M. R. Bridson, "The conjugacy and isomorphism problems for combable groups", Mathematische Annalen 327 (2003), no. 2, 305–314, https://doi.org/10.1007/s00208-003-0453-6; read in arXiv:math/0203109v1 (Theorem B in the introduction and Theorem 4.1 of arXiv:math/0203109v1).

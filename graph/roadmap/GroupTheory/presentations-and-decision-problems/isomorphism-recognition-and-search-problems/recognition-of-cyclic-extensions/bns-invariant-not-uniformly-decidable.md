# The Bieri–Neumann–Strebel invariant is not uniformly decidable

For a group of first Betti number one given by a finite presentation, and a point of its character sphere given by a homomorphism to $\mathbb Z$, no algorithm decides whether the point belongs to the group's Bieri–Neumann–Strebel invariant.

For finitely generated $G$, the character sphere $S(G)$ and the invariant $\Sigma^1(G, X)$ of a finite generating set $X$ of $G$ are as on the page on the [Bieri–Neumann–Strebel invariant](bns-invariant.md).

**Theorem (Cavallo, Delgado, Kahrobaei and Ventura).** No algorithm takes a group $G$ whose [first Betti number](../../../free-groups/automorphisms-of-free-groups/finite-index-subgroups-of-automorphism-groups-of/first-betti-rank.md) is $1$, given by a [finite presentation](../../finite-generation-and-presentation/finitely-presented-group.md) $\langle X \mid R \rangle$, together with a point $[\chi] \in S(G)$ given by integers $c_x$ ($x \in X$) such that $x \mapsto c_x$ defines a nonzero homomorphism $\chi \colon G \to \mathbb Z$ representing it, and [decides](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md) whether $[\chi] \in \Sigma^1(G, X)$, for the generating set $X$ of the given presentation. Since $G$ has first Betti number $1$, every point of $S(G)$ has such a representative, one of the two homomorphisms of $G$ onto $\mathbb Z$.

## Depends on

- [Character sphere and the Bieri–Neumann–Strebel invariant](bns-invariant.md)
- [Finitely presented group](../../finite-generation-and-presentation/finitely-presented-group.md)
- [First Betti number of a group](../../../free-groups/automorphisms-of-free-groups/finite-index-subgroups-of-automorphism-groups-of/first-betti-rank.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Recognizing P-by-Z groups among groups of first Betti number one is undecidable](recognizing-p-by-z-groups-of-betti-number-one-undecidable.md): the case fg.

## Expansion

This node is still to be broken down. A good expansion states and links:

- the computation of the two homomorphisms onto $\mathbb Z$ of a finitely presented group of first Betti number $1$, by abelianizing (proof of Theorem 6.4, p. 13);
- Proposition 6.3, that a finitely generated group is fg-by-$\mathbb Z$ exactly when $\Sigma^1(G, X)$ contains two antipodal points, for a finite generating set $X$ of $G$ (p. 13).

## Sources

- B. Cavallo, J. Delgado, D. Kahrobaei and E. Ventura, "Algorithmic recognition of infinite cyclic extensions", Journal of Pure and Applied Algebra 221 (2017), no. 9, 2157–2179, https://doi.org/10.1016/j.jpaa.2016.10.008 (not read; unverified); read in arXiv:1509.05879v2, whose numbering and pages are used here: Section 6, the character sphere and Definition 6.1 (pp. 11–12), Proposition 6.3 and Theorem 6.4 with its proof (p. 13).

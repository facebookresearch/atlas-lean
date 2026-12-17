# The equational theory of finite modular lattices is undecidable in a bounded number of variables

There is a number N such that no algorithm decides, for lattice identities in at most N variables, whether they hold in every finite modular lattice.

**Theorem (Herrmann).** Let $n$ be the number of generator symbols in a finite group presentation for which the restricted word problem over finite groups is unsolvable (Slobodskoi). Then the set of lattice identities in $n + 6$ variables that are valid in all finite [modular lattices](../modular-lattice.md) is not recursive (Theorem 1.2 of the source).

The result adapts to every class of finite modular lattices that contains the particular lattices built in the proof from the finite groups of a class with unsolvable restricted word problem. For modular lattices in general, undecidability of the restricted word problem (with $5$ generators) and of the triviality problem goes back to Hutchinson and Lipshitz and holds for every class containing the subspace lattice of an infinite-dimensional vector space.

## Depends on

- [Modular lattice](../modular-lattice.md)
- [Group](../../../GroupTheory/group-basics/group.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on


- [Projective presentations within a class of algebras](projective-algebra-presentations.md)
- [Reducing quasi-identities to identities using a projective presentation](projective-quasi-identity-reduction.md)
- [Frames in modular lattices](modular-lattice-frames.md)
- [Stable elements relative to a modular lattice frame](stable-elements-of-frames.md)

## Expansion

The linked definitions specify projective presentations, frames, and stability. The linked reduction lemma translates group quasi-identities into lattice identities once the projective presentation and the two model conditions are supplied. The application requires the following further results:

- Slobodskoi’s fixed finite group presentation with an undecidable restricted word problem over finite groups (Theorem 1.1).
- The construction in free modular lattices of a tower with one skew $(4,3)$-frame per group generator, and the effective projective presentation of the tower on $n+6$ generators (Theorem 3.9 and Corollary 3.10).
- The lattice-term operations on the stable elements and the tower reductions that produce stable group generators, preserve previously obtained generators, and impose each new relator without losing the earlier ones or changing the prescribed images in the canonical models (Observation 4.3, §§5.1–5.3, and §8).
- The construction of finite models from submodule lattices over the group ring $(\mathbb Z/p^2\mathbb Z)[G]$, including the pieces over $(\mathbb Z/p\mathbb Z)[G]$, and the gluing of the single-generator models into a tower that retains the embedding of the finite group (§6.1, Fact 7.2, Lemma 7.3, and Theorem 7.4).
- The verification in §8 that these constructions supply the terms, closure of the interpreted finite groups, and embeddings required by Lemma 2.4 for the fixed group presentation, with the resulting lattice identities using at most $n+6$ variables.

## Sources

- Christian Herrmann, "On the equational theory of finite modular lattices", *Order* 42(3), 2025, pp. 755–784, doi:[10.1007/s11083-025-09707-y](https://doi.org/10.1007/s11083-025-09707-y); read as arXiv:2406.04237v5, <https://arxiv.org/abs/2406.04237v5>, whose numbering is used: the abstract, Theorem 1.1 (Slobodskoi) and Theorem 1.2 in Section 1, the reduction of quasi-identities to identities in Subsection 2.4, and Section 8 ("Unsolvability").

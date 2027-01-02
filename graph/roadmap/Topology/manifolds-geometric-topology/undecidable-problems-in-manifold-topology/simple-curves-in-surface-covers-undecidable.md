# Deciding whether a normal subgroup of a surface group contains an essential simple closed curve is undecidable

There is no algorithm that decides, for a regular covering space of a surface of genus at least two given by its normal subgroup of the fundamental group, whether that subgroup contains an element represented by a homotopically nontrivial simple closed curve on the surface.

Let $S$ be a pointed surface, not necessarily closed, of genus at least $2$, and let $\tilde{S} \to S$ be a regular covering space, so that $\pi_1(\tilde{S})$ is identified with a normal subgroup of $\pi_1(S)$. A loop on $S$ is *simple* if it is freely homotopic to an embedded closed curve.

**Theorem (Irmer).** There does not exist an algorithm that determines whether a normal subgroup $\pi_1(\tilde{S}) \subset \pi_1(S)$ contains a word representing a homotopically nontrivial simple closed curve on $S$.

Conventions: regular covers enter as finite data through their deck transformation groups $\pi_1(S) / \pi_1(\tilde{S})$, which the proof builds from finite group presentations. Simplicity refers to curves on $S$, not on $\tilde{S}$. For a single given word in $\pi_1(S)$ there are classical algorithms deciding whether it represents a simple curve; the source notes that deciding whether a given simple curve lies in $\pi_1(\tilde{S})$ is undecidable as well (Corollary 5). The answer depends on how $\pi_1(\tilde{S})$ sits inside $\pi_1(S)$, not only on its isomorphism type.

## Depends on

- [Normal subgroup](../../../GroupTheory/group-basics/normal-subgroup.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on


- [Novikov–Boone theorem (unsolvability of the word problem)](../../../GroupTheory/presentations-and-decision-problems/word-problem-for-groups/novikov-unsolvable.md)
- [Mod-two homology cover of a closed orientable surface](mod-two-homology-cover.md)
- [Squares of simple nonseparating curves normally generate the mod-two kernel](simple-squares-generate-mod-two-kernel.md)
- [Intersecting conjugates gives a regular cover of the base surface](regular-core-of-mod-two-tower.md)
- [An essential simple closed curve lifts to the mod-two homology cover](essential-curve-in-mod-two-cover.md)

## Expansion

The linked pages give the mod-two homology cover $S_2\to S$, the normal generation of its subgroup by one simple nonseparating square for each nonzero mod-two homology class, the normal intersection of the translated covering subgroups, and the existence of an essential simple curve on $S$ whose class belongs to the subgroup of $S_2$.

The remaining group-theoretic steps are to prove that the chosen squares freely generate a subgroup and to justify the effective Rabin-style construction in Section 5.2. For a fixed finitely presented group $H$ with unsolvable word problem and an input word $w$, the free products and HNN relations must produce a finitely presented group $D_w$ that is trivial exactly when $w=1$ in $H$. The reduction also requires realizing $D_w$ as the deck group of a regular cover $S'_2\to S_2$ with the prescribed images of the squares, and obtaining finite deck-group data for the resulting regular cover $\widetilde S_2\to S$ after intersecting the translates.

In the case $w=1$, one must identify $\widetilde S_2\to S$ with $S_2\to S$; the linked essential-curve result then applies. In the case $w\ne 1$, one must show that every element of the intersection lies in $[\pi_1(S),[\pi_1(S),\pi_1(S)]]$ or has nonzero nonprimitive integral homology class, and justify why each alternative precludes an essential simple representative on $S$. These two cases give the reduction from the word problem to simple-curve existence. The extension beyond closed orientable surfaces also requires the boundary modifications and the passage through a double cover in the nonorientable case.

The separate result about membership of a given simple curve still requires the deck-group embedding of finitely presented groups in Corollary 4 and the effective reduction in Corollary 5, in which a designated group element is represented by the image of a simple curve on the base.

## Sources

- Ingrid Irmer, *Finding simple curves in surface covers is undecidable*, Geom. Dedicata 206 (2020), no. 1, 201–210, https://doi.org/10.1007/s10711-019-00482-w, read in the copy arXiv:1806.03700v2, whose numbering is used here: the statement is Theorem 1 there, proved in Section 5 with Lemma 6, and Corollaries 4 and 5 are in Section 3.
- Michael O. Rabin, *Recursive unsolvability of group theoretic problems*, Ann. of Math. (2) 67 (1958), no. 1, 172–194, https://doi.org/10.2307/1969933, whose construction the proof modifies; cited beside the copy read above.

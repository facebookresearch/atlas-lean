# The first-order theory of free lattices is undecidable

The first-order theory of the class of free lattices, that of the finitely generated free lattices, and the theory of each single free lattice on at least three generators are undecidable, whereas the universal theory of infinite free lattices is decidable.

**Theorem (Nation and Paolini).** In the language $\{\leq\}$:

1. the first-order theory of the class of [free lattices](free-lattices.md) is undecidable;
2. the first-order theory of the class of finitely generated free lattices is undecidable;
3. for every cardinal $\kappa \geq 3$, the first-order theory $\mathrm{Th}(\mathbf{F}_\kappa)$ is undecidable.

The decidability of the universal theory of infinite free lattices is proved in the second paper of the series, J. B. Nation and G. Paolini, "Elementary properties of free lattices II: Decidability of the universal theory", *Selecta Mathematica* 32(2), Paper No. 41, 2026, doi:10.1007/s00029-026-01147-9, which the source cites, as a preprint, in its abstract and Section 1. For $\kappa = 1, 2$ the free lattice is finite (one or four elements), so its theory is decidable; $\mathbf{F}_3$ is the first infinite free lattice. This remark is not in the source; it is in Nation's lecture notes (Chapter 6: $\mathrm{FL}(2)$ has four elements and $\mathrm{FL}(n)$ is infinite for $n \ge 3$).

## Depends on

- [Free lattices](free-lattices.md)
- [Complete theory of a first-order structure](../../../first-order-logic/theory-of-structure.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

- [Existential-universal sentences about finite nice bipartite posets translate into sentences about free lattices](nice-bipartite-poset-sentences-translate-to-free-lattices.md)
- [The free lattice on countably many generators embeds into the free lattice on three generators](free-lattice-on-countably-many-generators-embeds-in-three.md)

## Proof depends on

- [The ∃∀-theory of finite nice bipartite graphs is hereditarily undecidable](../theories-of-finite-structures/sigma-2-theory-of-restricted-finite-bipartite.md)

## Proof sketch

Nies's undecidability result and the graph–poset translation of Corollary 2.7 supply an undecidable set of sentences on finite nice bipartite posets. Lemma 4.4 sends these to sentences on free lattices. A finite counterexample poset supplies a witness in a finitely generated free lattice, so this gives both class-theory results (Theorem 4.5).

For fixed $\kappa\ge3$, use the particular Whitman embedding of Lemma 5.3 to put each finite counterexample code in $\mathbf F_3\subseteq\mathbf F_\kappa$. Lemma 5.5 checks the canonical meet of joins after substitution and identifies its $E$-set with the same poset. The test that the code is below no ambient generator also follows by evaluations in the two-element lattice: setting any one of the first three generators to zero and the other two to one makes all four initial Whitman terms one, and all subsequent terms in them remain one. For any additional free generator set that generator to zero and the first three to one. The code is therefore a witness against the translation in $\mathbf F_\kappa$. This use of the canonical code, not mere preservation of a first-order sentence by a lattice embedding, gives Theorem 5.6.

## Sources

- J. B. Nation and G. Paolini, "Elementary properties of free lattices III: Undecidability of the full theory", *Proceedings of the American Mathematical Society* 154(11):4893–4901, 2026, doi:10.1090/proc/17766; read as arXiv:2511.13149v1, <https://arxiv.org/abs/2511.13149v1>: Theorem 1.1 of arXiv:2511.13149v1 and its proof (Fact 2.3 from Nies, Corollary 2.7, Lemmas 3.1–4.4, Theorem 4.5, and Section 5 for $\mathbf{F}_3$).
- J. B. Nation, *Notes on Lattice Theory*, lecture notes, read in the author's open copy at <https://math.hawaii.edu/~jb/math618/LTNotes.pdf>: Chapter 6 (the sizes of $\mathrm{FL}(n)$).

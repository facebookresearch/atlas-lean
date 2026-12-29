# Undecidability of first-order theories of free lattices

**Theorem (Nation and Paolini).** In the language $\{\le\}$:

1. the first-order theory of the class of [free lattices](free-lattices.md), the set of sentences true in every free lattice, is undecidable;
2. the set of sentences true in every finitely generated free lattice is undecidable;
3. for each cardinal $\kappa\ge3$, the theory $\mathrm{Th}(\mathbf F_\kappa)$ of the single free lattice $\mathbf F_\kappa$ is undecidable.

## Depends on

- [Free lattices](free-lattices.md)
- [Complete theory of a first-order structure](../../../first-order-logic/theory-of-structure.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The ∃∀-theory of nice bipartite posets is undecidable](existsforall-theory-of-nice-bipartite-posets-is-undecidable.md)
- [Transfer of ∃∀-sentences from nice bipartite posets to free lattices](transfer-from-nice-bipartite-posets-to-free-lattices.md) — items 1 and 2
- [The word of a nice bipartite poset inside the free lattice on three generators](the-word-of-a-nice-bipartite-poset-in-f3.md) — item 3, together with item 1 of [Transfer of ∃∀-sentences from nice bipartite posets to free lattices](transfer-from-nice-bipartite-posets-to-free-lattices.md)

## Remarks

The source's claims beyond the statement above. Whether a universal sentence holds in every infinite free lattice is decidable; this is the subject of the second paper of the series, J. B. Nation and G. Paolini, "Elementary properties of free lattices II: Decidability of the universal theory", *Selecta Mathematica* 32(2), Paper No. 41, 2026, doi:10.1007/s00029-026-01147-9 (not read; unverified), which the source cites, as a preprint, in its abstract and Section 1.

For $\kappa=1,2$ the free lattice is finite, so its theory is decidable, and $\mathbf F_3$ is the first infinite free lattice. This remark is not in the source; it follows from Nation's lecture notes (Chapter 6, p. 64: $\mathrm{FL}(2)$ has four elements and $\mathrm{FL}(n)$ is infinite for $n\ge3$).

## Sources

- J. B. Nation and G. Paolini, "Elementary properties of free lattices III: Undecidability of the full theory", *Proceedings of the American Mathematical Society* 154(11):4893–4901, 2026, doi:10.1090/proc/17766; read as arXiv:2511.13149v1, <https://arxiv.org/abs/2511.13149v1>: Theorem 1.1, Section 1, p. 1, and its proof: Theorem 4.5, p. 6 (items 1 and 2), and Theorem 5.6, p. 7 (item 3).
- J. B. Nation, *Notes on Lattice Theory*, lecture notes, read in the author's open copy at <https://math.hawaii.edu/~jb/math618/LTNotes.pdf>: Chapter 6, p. 64 (the sizes of $\mathrm{FL}(n)$).

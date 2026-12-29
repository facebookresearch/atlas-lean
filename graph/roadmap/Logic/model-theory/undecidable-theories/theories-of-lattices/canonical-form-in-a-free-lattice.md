# Canonical form in a free lattice

Let $X$ be a nonempty set, and consider the [lattice terms](../term.md) over $X$ and the [element of the free lattice](../of-term.md) $\mathrm{FL}(X)$ that each term represents; every element of $\mathrm{FL}(X)$ is represented by some term. The length of a term is its total number of symbols. For $w\in\mathrm{FL}(X)$, the terms of minimal length with value $w$ differ only by the associative and commutative laws; any of them is the *canonical form* of $w$.

If $w$ is a proper join, its canonical form is, up to these laws, $t_1\vee\cdots\vee t_n$ with $n\ge2$ and no $t_i$ a join, and the values of $t_1,\ldots,t_n$ are the *canonical joinands* of $w$; each canonical joinand is a generator or a proper meet. Dually, the canonical form of a proper meet $w$ is $t_1\wedge\cdots\wedge t_n$ with $n\ge2$ and no $t_i$ a meet, and the values of the $t_i$ are the *canonical meetands* of $w$, each a generator or a proper join.

## Depends on

- [Free lattices](free-lattices.md)
- [Term](../term.md)
- [Of Term](../of-term.md)
- [Whitman's conditions in a free lattice](whitman-conditions-in-a-free-lattice.md) — proper joins and proper meets

## Proof depends on

- [Whitman's conditions in a free lattice](whitman-conditions-in-a-free-lattice.md) — the uniqueness of the minimal-length term (Theorem 6.7 of the notes) rests on Whitman's condition

## Sources

- J. B. Nation, *Notes on Lattice Theory*, lecture notes, read in the author's open copy at <https://math.hawaii.edu/~jb/math618/LTNotes.pdf>: Chapter 6, the lattice terms $W(X)$ in the proof of Theorem 6.1, p. 63; the length of a term, p. 68; Theorem 6.7, the canonical form and the canonical joinands and meetands, p. 69.
- J. B. Nation and G. Paolini, "Elementary properties of free lattices III: Undecidability of the full theory", *Proceedings of the American Mathematical Society* 154(11):4893–4901, 2026, doi:10.1090/proc/17766; read as arXiv:2511.13149v1, <https://arxiv.org/abs/2511.13149v1>: Section 3, p. 3, for canonical joinands.

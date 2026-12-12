# Binary-cut derivations can use axioms as left premises

Fix $m\in\mathbb{N}$. Let $L\mathrm{cut}_m$ be the bounded, cut-only calculus of [Bounded Lambek derivations reduce to binary cuts](bounded-binary-cut-decomposition.md). Let $L\mathrm{cut}^{-}_m$ have the same axioms, with the additional restriction that the left premise of every cut must be an axiom. For every sequent $\Phi\to A$,

$$
L\mathrm{cut}^{-}_m\vdash\Phi\to A
\quad\Longleftrightarrow\quad
L\mathrm{cut}_m\vdash\Phi\to A.
$$

## Depends on

- [Bounded Lambek derivations reduce to binary cuts](bounded-binary-cut-decomposition.md)
- [Derivability in the Lambek calculus](../../np-completeness/strings-and-puzzles/lambek-calculus-derivability/derivable.md)

## Proof depends on

- [Bounded Lambek derivations reduce to binary cuts](bounded-binary-cut-decomposition.md)

## Proof sketch

Only the right-to-left implication needs proof. Induct on the length of the $L\mathrm{cut}^{-}_m$ derivation of a cut's left premise. When that premise itself ends in a cut, reassociate the two cuts so that its left premise is used first; the induction measure decreases. Repeating the rearrangement makes the left premise of every cut an axiom.

## Sources

- M. Pentus, "Lambek grammars are context free", in *Proceedings of the Eighth Annual IEEE Symposium on Logic in Computer Science (LICS 1993)*, IEEE, 1993, 429–433, [doi:10.1109/LICS.1993.287565](https://doi.org/10.1109/LICS.1993.287565). Section 2, Lemma 1 and its proof, p. 430.

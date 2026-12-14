# Bounded Lambek derivations reduce to binary cuts

Fix $m\in\mathbb{N}$ and let $L\mathrm{cut}_m$ be the calculus of [Type length and the bounded cut calculi](bounded-cut-calculi.md). Then

$$
L\mathrm{cut}_m\vdash B_1\cdots B_n\to D
$$

if and only if $B_1\cdots B_n\to D$ is derivable in the Lambek calculus and $\lVert B_i\rVert,\lVert D\rVert\leq m$ for every $i$.

## Depends on

- [Type length and the bounded cut calculi](bounded-cut-calculi.md)
- [Types of the Lambek calculus](../../../np-completeness/strings-and-puzzles/lambek-calculus-derivability/ltype.md)
- [Derivability in the Lambek calculus](../../../np-completeness/strings-and-puzzles/lambek-calculus-derivability/derivable.md)

## Proof depends on

- [Cut elimination for the Lambek calculus](cut-elimination.md)
- [Thin Lambek sequents admit bounded binary-cut derivations](thin-sequent-binary-decomposition.md)

## Proof sketch

The forward implication follows from the axioms and cut rule of $L\mathrm{cut}_m$. Conversely, take a cut-free derivation of $B_1\cdots B_n\to D$ and expand each identity axiom into identities at primitive types, by induction on the type. Replace the primitive type used by each resulting axiom instance with a fresh primitive type throughout the descendants of that instance. The resulting end sequent is thin and has the same type lengths. Apply the thin-sequent result, then replace the fresh primitive types by their original types in the resulting $L\mathrm{cut}_m$ derivation.

## Sources

- M. Pentus, "Lambek grammars are context free", in *Proceedings of the Eighth Annual IEEE Symposium on Logic in Computer Science (LICS 1993)*, IEEE, 1993, 429–433, [doi:10.1109/LICS.1993.287565](https://doi.org/10.1109/LICS.1993.287565). Section 2, Theorem 1, p. 430; proof in Section 3, p. 433.

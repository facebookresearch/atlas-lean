# Subsets closed under inversion

Let $X$ have an operation $x\mapsto x^{-1}$ with $(x^{-1})^{-1}=x$ for every $x$. For $S\subseteq X$, write $S^{-1}=\{x\in X:x^{-1}\in S\}$. Then $S^{-1}=S$ if and only if $x^{-1}\in S$ for every $x\in S$. The condition also applies to the empty set.

## Idea

Think of inversion as pairing each element with its inverse, allowing an element to be its own partner.

## Statements

- [A membership test for inversion symmetry](inversion-closure.md) — `Set.isSelfInv_iff_forall_inv_mem`.
- [Adjoining the inverses gives an inversion-stable set](adjoining-inverses.md)

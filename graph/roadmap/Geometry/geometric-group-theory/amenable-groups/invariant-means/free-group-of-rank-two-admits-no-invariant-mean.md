# The free group of rank two admits no left-invariant mean

The free group $F=F(a,b)$ of rank $2$ admits no left-invariant mean.

**Proof.** Suppose $m$ were one, and let $A\subseteq F$ be the set of elements whose reduced word starts with a non-zero power of $a$. Every element outside $A$ lies in $a^{-1}A$, so $F=A\cup a^{-1}A$, and left invariance gives $1\le m(\chi_A)+m(\chi_{a^{-1}A})=2\,m(\chi_A)$. On the other hand the sets $A$, $bA$ and $b^2A$ are pairwise disjoint, so $3\,m(\chi_A)\le1$, a contradiction.

Löh argues with the mirror image: right translates of the set of reduced words ending in a non-zero power of $a$, using the right-translation action described in [Left-invariant mean on a group](../left-invariant-mean.md).

## Depends on

- [Left-invariant mean on a group](../left-invariant-mean.md)
- [Free group](../../../../GroupTheory/free-groups/free-group.md)

## Proof depends on

- [Reduced-word normal form of an element of a free group](../../../../GroupTheory/free-groups/reduced-words-and-normal-forms/normal-form-for-free-groups.md)
- [Left-invariant mean on a group](../left-invariant-mean.md)

## Sources

- Clara Löh, *Group Cohomology*, lecture notes, Universität Regensburg, summer semester 2019 (version of July 30, 2019), [author-hosted notes](https://loeh.app.uni-regensburg.de/teaching/grouphom_ss19/lecture_notes.pdf), Example 2.1.15.

# Finitely generated group

A group $G$ is **finitely generated** if it has a finite subset $S$ that generates it, that is, the smallest subgroup of $G$ containing $S$ is $G$ itself; equivalently, every element of $G$ is a finite product of elements of $S$ and their inverses.

As a Mathlib declaration, `Group.FG G` is `IsMulFG G`, finite generation as a semigroup: some finite subset $T\subseteq G$ has every element of $G$ as a non-empty finite product of elements of $T$. For a group the two notions agree, since $S\cup S^{-1}\cup\{1\}$ generates $G$ as a semigroup whenever $S$ generates it as a group (`Group.fg_iff`).

## Sources

- Mathlib, [`Group.FG`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Finiteness.lean#L745 "Group.FG").
- Clara Löh, *Geometric Group Theory*, lecture notes, Universität Regensburg, summer semester 2022 (version of July 29, 2022), [author-hosted notes](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf), Definition 1.2.1.
- J. S. Milne, *Group Theory*, version 4.01 (November 6, 2025), [author-hosted notes](https://www.jmilne.org/math/CourseNotes/GT.pdf), Chapter 1, "Subgroups" (generated subgroups).

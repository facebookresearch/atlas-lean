# The free group on one generator is infinite cyclic

Let $\alpha$ be a set with exactly one element $a$, and let $F(\alpha)$ be the free group on $\alpha$. Sending an element of $F(\alpha)$, represented by a word $a^{\varepsilon_1}\cdots a^{\varepsilon_k}$ with each $\varepsilon_i\in\{1,-1\}$, to its exponent sum $\varepsilon_1+\dots+\varepsilon_k$ is a group isomorphism from $F(\alpha)$ onto the additive group of integers $\mathbb{Z}$, written multiplicatively. Its inverse sends an integer $m$ to $a^m$.

## Sources

- Mathlib, [`FreeGroup.mulEquivIntOfUnique`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/FreeGroup/Basic.lean#L961 "FreeGroup.mulEquivIntOfUnique").
- J. S. Milne, *Group Theory*, version 4.01 (November 6, 2025), [author-hosted notes](https://www.jmilne.org/math/CourseNotes/GT.pdf), Chapter 2, the paragraph after Corollary 2.5 (p. 34).
- Clara Löh, *Geometric Group Theory*, lecture notes, Universität Regensburg, summer semester 2022 (version of July 29, 2022), [author-hosted notes](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf), Example 1.2.5, first item (p. 19).

# Splitting of a group extension

Let $1 \to N \xrightarrow{\iota} E \xrightarrow{\pi} G \to 1$ be a group extension. A *splitting* of it is a homomorphism $s\colon G \to E$ with $\pi \circ s = \mathrm{id}_G$.

**Remark (not part of the linked declaration).** The extension *splits* if it has a splitting. Equivalently, $E$ has a subgroup that $\pi$ maps isomorphically onto $G$, by Milne, p. 51, conditions (a) and (b).

## Sources

- J. S. Milne, *Group Theory*, version 4.01 (2025), <https://www.jmilne.org/math/CourseNotes/GT.pdf>, Chapter 3, "Extensions of groups", p. 51, conditions (a) and (b).
- C. Löh, *Geometric Group Theory*, lecture notes, version of July 29, 2022, <https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf>, Remark 1.3.4, pp. 31–32.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`GroupExtension.Splitting`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/GroupExtension/Defs.lean#L270 "GroupExtension.Splitting").

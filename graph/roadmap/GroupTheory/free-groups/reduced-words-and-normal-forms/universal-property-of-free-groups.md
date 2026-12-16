# Universal property of the free group on a set

Let $S$ be a set, let $F(S)$ be the free group on $S$, with canonical map $\iota:S\to F(S)$, and let $G$ be a group. Composition with $\iota$ is a bijection

$$
\operatorname{Hom}(F(S),G)\ \longrightarrow\ \operatorname{Map}(S,G),\qquad \varphi\longmapsto\varphi\circ\iota .
$$

Its inverse sends a map $f:S\to G$ to the unique group homomorphism $F(S)\to G$ that sends $\iota(s)$ to $f(s)$ for every $s\in S$; on a word it multiplies out the values $f(s)$ and $f(s)^{-1}$ letter by letter.

## Sources

- Mathlib, [`FreeGroup.lift`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/FreeGroup/Basic.lean#L672 "FreeGroup.lift").
- J. S. Milne, *Group Theory*, version 4.01 (November 6, 2025), [author-hosted notes](https://www.jmilne.org/math/CourseNotes/GT.pdf), Chapter 2, Proposition 2.3 and Remark 2.4.
- Clara Löh, *Geometric Group Theory*, lecture notes, Universität Regensburg, summer semester 2022 (version of July 29, 2022), [author-hosted notes](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf), Definition 1.2.4, Proposition 1.2.6 and Theorem 1.2.7.

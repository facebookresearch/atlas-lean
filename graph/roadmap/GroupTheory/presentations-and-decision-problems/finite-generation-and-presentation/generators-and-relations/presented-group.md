# Group given by generators and relations

Let $S$ be a set and let $R$ be a subset of the free group $F(S)$. The group **presented by** generators $S$ and relations $R$ is the quotient

$$
\langle S\mid R\rangle=F(S)/\langle\!\langle R\rangle\!\rangle
$$

of $F(S)$ by the normal closure $\langle\!\langle R\rangle\!\rangle$ of $R$, the smallest normal subgroup containing $R$. Each $s\in S$ gives the element of $\langle S\mid R\rangle$ represented by $s$. A **presentation** of a group $G$ is a pair $(S,R)$ together with an isomorphism $G\cong\langle S\mid R\rangle$; a relation $w=w'$ stands for the relator $w\,w'^{-1}$.

## Sources

- Mathlib, [`PresentedGroup`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/PresentedGroup.lean#L42 "PresentedGroup").
- J. S. Milne, *Group Theory*, version 4.01 (November 6, 2025), [author-hosted notes](https://www.jmilne.org/math/CourseNotes/GT.pdf), Chapter 2, "Generators and relations".
- Clara Löh, *Geometric Group Theory*, lecture notes, Universität Regensburg, summer semester 2022 (version of July 29, 2022), [author-hosted notes](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf), Definition 1.2.17.

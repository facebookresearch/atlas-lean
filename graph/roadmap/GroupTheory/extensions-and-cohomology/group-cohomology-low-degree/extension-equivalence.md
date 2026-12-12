# Equivalence of group extensions

Consider two extensions of a group $Q$ by a group $N$, with middle groups $E$ and $E'$, kernel inclusions $i,i'$ and quotient maps $p,p'$. An equivalence from the first extension to the second is a group isomorphism $u:E\to E'$ satisfying $u\circ i=i'$ and $p'\circ u=p$. Thus the endpoint maps in the comparison of the two exact sequences are the identities on the specified groups $N$ and $Q$.

## Sources

- J. S. Milne, [*Group Theory*](https://www.jmilne.org/math/CourseNotes/GT.pdf), version 4.01 (2025), Chapter 3, “Extensions of groups”, p. 51 (diagram defining isomorphic extensions).
- C. Löh, [*Group Cohomology*](https://loeh.app.uni-regensburg.de/teaching/grouphom_ss19/lecture_notes.pdf), summer semester 2019, §1.5.2, Definition 1.5.6, p. 32.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [GroupExtension.Equiv](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/GroupExtension/Defs.lean#L155 "GroupExtension.Equiv").

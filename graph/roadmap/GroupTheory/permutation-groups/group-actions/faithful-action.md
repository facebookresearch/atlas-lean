# Faithful action

Let $M$ and $X$ be sets with a map $M \times X \to X$, written $(m, x) \mapsto m \cdot x$; for instance an [action](group-action.md) of a group $G$ on $X$. The map is *faithful* (some authors say *effective*) if different elements of $M$ act differently at some point: whenever $m_1, m_2 \in M$ satisfy $m_1 \cdot x = m_2 \cdot x$ for every $x \in X$, then $m_1 = m_2$.

## Sources

- K. Conrad, *Group actions*, expository notes, https://kconrad.math.uconn.edu/blurbs/grouptheory/gpaction.pdf (PDF dated 8 December 2025), Definition 2.17, p. 9, for a group acting on a set.
- J. S. Milne, *Group Theory*, version 4.01 (2025), https://www.jmilne.org/math/CourseNotes/GT.pdf, Chapter 4, Definition 4.1, p. 57, where an action of a group is called faithful (or effective) when its homomorphism to the symmetric group is injective.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`FaithfulSMul`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Action/Faithful.lean#L47 "FaithfulSMul"), in `Mathlib.Algebra.Group.Action.Faithful`, for an arbitrary map $M \times X \to X$.

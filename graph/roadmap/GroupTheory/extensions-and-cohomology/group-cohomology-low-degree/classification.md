# Second cohomology classifies extensions with abelian kernel

Fix a group $Q$ and an abelian group $A$ with a specified left $Q$-action by automorphisms. There is a bijection between $H^2(Q,A)$ and the equivalence classes of group extensions of $Q$ by $A$ inducing that action. It sends $[c]$ to the equivalence class $[E_c]$ of the extension with twisted multiplication on $A\times Q$. In the reverse direction, choose a set-theoretic section $s:Q\to E$ of the extension projection: the corresponding class is represented by the factor set $c_s$ given by

$$
i(c_s(q,r))=s(q)s(r)s(qr)^{-1},
$$

where $i:A\to E$ is the specified inclusion. Equivalence here fixes both $A$ and $Q$, not just the isomorphism type of the middle group.

## Depends on

- [Group extension](../semidirect-products-and-split-extensions/group-extension.md)
- [Equivalence of group extensions](extension-equivalence.md)
- [The quotient action on an abelian kernel](quotient-action.md)
- [Second cohomology as a quotient of two-cocycles](second-cohomology.md)
- [Cocycle](../finiteness-of-extensions-by-lattices/cocycle.md)
- [Building an extension from a two-cocycle](extension-from-cocycle.md)

## Proof depends on

- [Changing the section changes the factor set by a coboundary](changing-section.md)
- [Cocycle mul cocycle](../finiteness-of-extensions-by-lattices/cocycle-mul-cocycle.md)
- [Coord](../finiteness-of-extensions-by-lattices/coord.md)
- [Equiv Of Cocycle Eq](../finiteness-of-extensions-by-lattices/equiv-of-cocycle-eq.md)

## Sources

- C. Löh, [*Group Cohomology*](https://loeh.app.uni-regensburg.de/teaching/grouphom_ss19/lecture_notes.pdf), summer semester 2019, §1.5.2, Definition 1.5.9 and Theorem 1.5.10, pp. 33–34; construction and proof, pp. 34–37.
- J. S. Milne, [*Class Field Theory*](https://www.jmilne.org/math/CourseNotes/CFT.pdf), version 4.03 (2020), Chapter II, §1, Example 1.18(b), p. 65.

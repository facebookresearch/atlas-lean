# Changing the section changes the factor set by a coboundary

In an extension $1\to A\xrightarrow{i}E\xrightarrow{p}Q\to1$ with abelian kernel, give $A$ its induced $Q$-action and write its operation additively. For a set-theoretic section $s$ of $p$, write $c_s(q,r)$ for the element of $A$ satisfying $s(q)s(r)=i(c_s(q,r))s(qr)$. If $s'$ is another section, write $s'(q)=i(b(q))s(q)$. Then for every $q,r\in Q$,

$$
c_{s'}(q,r)-c_s(q,r)=q\cdot b(r)-b(qr)+b(q).
$$

In particular, $s$ and $s'$ determine the same class in $H^2(Q,A)$. Neither section is required to be a homomorphism.

## Depends on

- [Group extension](../semidirect-products-and-split-extensions/group-extension.md)
- [The quotient action on an abelian kernel](quotient-action.md)
- [Cocycle](../finiteness-of-extensions-by-lattices/cocycle.md)
- [Second cohomology as a quotient of two-cocycles](second-cohomology.md)

## Proof depends on

- [Apply mul inl](../finiteness-of-extensions-by-lattices/apply-mul-inl.md)
- [Cocycle mul cocycle](../finiteness-of-extensions-by-lattices/cocycle-mul-cocycle.md)

## Sources

- C. Löh, [*Group Cohomology*](https://loeh.app.uni-regensburg.de/teaching/grouphom_ss19/lecture_notes.pdf), summer semester 2019, §1.5.2, proof of Theorem 1.5.10, “Choosing a section” and “Changing the section”, pp. 34–35.
- J. S. Milne, [*Class Field Theory*](https://www.jmilne.org/math/CourseNotes/CFT.pdf), version 4.03 (2020), Chapter II, §1, Example 1.18(b), p. 65.

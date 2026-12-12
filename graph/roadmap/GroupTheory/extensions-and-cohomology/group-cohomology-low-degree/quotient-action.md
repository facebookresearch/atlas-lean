# The quotient action on an abelian kernel

Let $1\to A\xrightarrow{i}E\xrightarrow{p}Q\to1$ be a group extension with $A$ abelian. Conjugation in $E$ induces an action of $Q$ by automorphisms of $A$: for $q\in Q$ and $a\in A$, the element $q\cdot a$ is specified by

$$
i(q\cdot a)=e\,i(a)\,e^{-1},\qquad p(e)=q.
$$

This does not depend on the lift $e$. Equivalent extensions induce the same action on $A$.

*Formalization note.* The declaration packages the action as a homomorphism $\rho : Q \to \operatorname{Aut}(A)$ with $i(\rho(q)(a)) = e\,i(a)\,e^{-1}$ for every lift $e$ of $q$, and states the second claim for equivalent extensions with the same kernel $A$ and quotient $Q$: the conjugation homomorphism of an equivalent extension with projection $p' : E' \to Q$ is $\rho \circ p'$.

## Expansion

Statement prerequisites:

- [Group extension](../semidirect-products-and-split-extensions/group-extension.md)
- [Abelian group](../../group-basics/abelian-group.md)
- [Action of a monoid or a group on a set](../../permutation-groups/group-actions/group-action.md)
- [Automorphism group](../../automorphisms/inner-automorphisms-and-characteristic-subgroups/automorphism-group.md)
- [Equivalence of group extensions](extension-equivalence.md)

## Sources

- C. Löh, [*Group Cohomology*](https://loeh.app.uni-regensburg.de/teaching/grouphom_ss19/lecture_notes.pdf), summer semester 2019, §1.5.2, Remark 1.5.7, pp. 32–33.
- J. S. Milne, [*Class Field Theory*](https://www.jmilne.org/math/CourseNotes/CFT.pdf), version 4.03 (2020), Chapter II, §1, Example 1.18(b), p. 65.
